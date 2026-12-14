module

public import Hilbert16.Flags.RecedingJets

@[expose] public section

/-! A growth parameter costs one factor per derivative.
No bound on the function value is needed. -/

noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags
variable {β E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {m : Filter β} {z : β → ℂ} {A B : β → ℝ} {N : ℕ} {f g : β → ℂ → E}

structure GradedJets (m : Filter β) (A : β → ℝ) (N : ℕ) (f : β → ℂ → E) (z : β → ℂ) : Prop where
  smooth : ∀ᶠ x in m,ContDiffAt ℝ N (f x) (z x)
  large : ∀ᶠ x in m,1 ≤ A x
  bound : ∃ C ≥ (1:ℝ),∀ᶠ x in m,∀ k,0 < k → k ≤ N → ‖iteratedFDeriv ℝ k (f x) (z x)‖ ≤ C*(A x)^k

namespace GradedJets
lemma combine (h : ∀ᶠ x in m,ContDiffAt ℝ N (f x) (z x)) (ha : ∀ᶠ x in m,1 ≤ A x)
    (ht : ∀ k,0 < k → k ≤ N → ∃ C : ℝ,∀ᶠ x in m,‖iteratedFDeriv ℝ k (f x) (z x)‖ ≤ C*(A x)^k) :
    GradedJets m A N f z := by
  have hh : ∀ k : Fin N,∃ C : ℝ,∀ᶠ x in m,‖iteratedFDeriv ℝ (k.val+1) (f x) (z x)‖ ≤ C*(A x)^(k.val+1) :=
    fun k => ht _ (by omega) k.isLt
  choose c hc using hh
  obtain ⟨C,hC⟩ := (Set.finite_range c).bddAbove
  refine ⟨h,ha,max 1 C,le_max_left _ _,?_⟩
  filter_upwards [eventually_all.mpr hc,ha] with x hx ha k hk hk'
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact (hx ⟨k,hk'⟩).trans (mul_le_mul_of_nonneg_right ((hC (mem_range_self _)).trans (le_max_right _ _)) (by positivity))

lemma of_receding {y : E} (h : RecedingJets m y N f z) (ha : ∀ᶠ x in m,1 ≤ A x) : GradedJets m A N f z := by
  refine combine h.smooth ha fun k hk hN => ⟨1,?_⟩
  filter_upwards [(h.jets k hk hN).eventually_le_const one_pos,ha] with x hx ha
  rw [one_mul];exact hx.trans (one_le_pow₀ ha)

lemma congr (h : GradedJets m A N f z) (he : ∀ᶠ x in m,f x =ᶠ[𝓝 (z x)] g x) : GradedJets m A N g z := by
  obtain ⟨C,hC,hh⟩ := h.bound
  refine ⟨(he.and h.smooth).mono fun _ h => h.2.congr_of_eventuallyEq h.1.symm,h.large,C,hC,?_⟩
  filter_upwards [he,hh] with x he hh k hk hN
  rw [← (he.iteratedFDeriv ℝ k).eq_of_nhds];exact hh k hk hN

lemma add (h : GradedJets m A N f z) (t : GradedJets m A N g z) : GradedJets m A N (f+g) z := by
  obtain ⟨C,hC,hh⟩ := h.bound
  obtain ⟨D,hD,ht⟩ := t.bound
  refine ⟨(h.smooth.and t.smooth).mono (fun _ h => h.1.add h.2),h.large,C+D,by linarith,?_⟩
  filter_upwards [h.smooth,t.smooth,hh,ht] with x hx hy hh ht k hk hN
  rw [Pi.add_apply,iteratedFDeriv_add_apply (hx.of_le (by exact_mod_cast hN)) (hy.of_le (by exact_mod_cast hN)),add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hh _ hk hN) (ht _ hk hN))

lemma zero (ha : ∀ᶠ x in m,1 ≤ A x) : GradedJets m A N (0 : β → ℂ → E) z := by
  refine ⟨.of_forall fun _ => contDiffAt_const,ha,1,le_rfl,?_⟩
  filter_upwards [ha] with x hx k hk hN
  simp only [Pi.zero_apply,iteratedFDeriv_zero,norm_zero,one_mul]
  positivity

lemma sum {I : Type} (s : Finset I) {F : I → β → ℂ → E} (ha : ∀ᶠ x in m,1 ≤ A x)
    (h : ∀ i ∈ s,GradedJets m A N (F i) z) : GradedJets m A N (∑ i ∈ s,F i) z := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty];exact zero ha
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

lemma cost (h : GradedJets m A N f z) {H : β → ℝ} {g : E → F}
    (hb : ∀ᶠ x in m,1 ≤ B x) (hg : ∀ᶠ x in m,ContDiffAt ℝ N g (f x (z x)))
    (hu : ∀ᶠ x in m,∀ j ≤ N,‖iteratedFDeriv ℝ j g (f x (z x))‖ ≤ H x)
    (he : ∀ k,0 < k → k ≤ N → ∃ K,∀ᶠ x in m,H x * (A x)^k ≤ K * (B x)^k) :
    GradedJets m B N (fun x => g ∘ f x) z := by
  obtain ⟨C,hC,hh⟩ := h.bound
  refine combine ((h.smooth.and hg).mono fun _ h => h.2.comp _ h.1) hb fun k hk hN => ?_
  obtain ⟨K,hK⟩ := he _ hk hN
  refine ⟨(k.factorial:ℝ)*C^k*K,?_⟩
  filter_upwards [h.smooth,h.large,hg,hu,hh,hK] with x hx ha hg hu hh hK
  have ht (j) (hj : 1 ≤ j) (hj' : j ≤ k) : ‖iteratedFDeriv ℝ j (f x) (z x)‖ ≤ (C*A x)^j := by
    rw [mul_pow]
    exact (hh j hj (hj'.trans hN)).trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hC (by omega)) (by positivity))
  refine (Transfer.Gevrey.jet_comp hx hg hN ht (fun j hj => hu j (hj.trans hN))).trans ?_
  rw [mul_pow,show (k.factorial:ℝ)*H x*(C^k*A x^k) = (k.factorial:ℝ)*C^k*(H x*A x^k) by ring,mul_assoc ((k.factorial:ℝ)*C^k)]
  exact mul_le_mul_of_nonneg_left hK (by positivity)

lemma linear (h : GradedJets m A N f z) (P : E →L[ℝ] F) : GradedJets m A N (fun x => P ∘ f x) z := by
  obtain ⟨C,hC,hh⟩ := h.bound
  refine combine (h.smooth.mono fun _ h => P.contDiff.contDiffAt.comp _ h) h.large fun k hk hN => ⟨‖P‖*C,?_⟩
  filter_upwards [h.smooth,hh] with x hx hh
  rw [mul_assoc]
  exact (P.norm_iteratedFDeriv_comp_left hx (by exact_mod_cast hN)).trans
    (mul_le_mul_of_nonneg_left (hh _ hk hN) (norm_nonneg _))

end GradedJets
end Hilbert16.Flags


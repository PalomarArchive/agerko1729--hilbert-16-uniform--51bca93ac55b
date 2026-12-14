module

public import Hilbert16.Flags.JetLoss

@[expose] public section

/-! Product estimates for finite jets with a common
vanishing factor. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags
variable {α X E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G] [NormedAddCommGroup X] [NormedSpace ℝ X]
  {l : Filter α} {V W : α → ℝ} {x : α → X} {f g : α → X → E} {N : ℕ}

private lemma bilin_bound (L : E →L[ℝ] F →L[ℝ] G) {f : X → E} {g : X → F} {y : X} {A B : ℝ} {k : ℕ}
    (hf : ContDiffAt ℝ N f y) (hg : ContDiffAt ℝ N g y) (hk : k ≤ N)
    (ha : ∀ j ≤ N,‖iteratedFDeriv ℝ j f y‖ ≤ A) (hb : ∀ j ≤ N,‖iteratedFDeriv ℝ j g y‖ ≤ B) :
    ‖iteratedFDeriv ℝ k (fun t => L (f t) (g t)) y‖ ≤ ‖L‖*2^k*A*B := by
  obtain ⟨O,hO,ho,hy⟩ := eventually_nhds_iff.mp ((hf.eventually (by simp)).and (hg.eventually (by simp)))
  have h' : ContDiffOn ℝ N f O := fun z hz => (hO z hz).1.contDiffWithinAt
  have h'' : ContDiffOn ℝ N g O := fun z hz => (hO z hz).2.contDiffWithinAt
  have hA := (norm_nonneg _).trans (ha k hk)
  have he := L.norm_iteratedFDerivWithin_le_of_bilinear h' h'' ho.uniqueDiffOn hy (n:=k) (by exact_mod_cast hk)
  rw [iteratedFDerivWithin_of_isOpen k ho hy] at he
  refine he.trans ?_
  have hh : (2:ℝ)^k = ∑ j ∈ Finset.range (k+1),(k.choose j:ℝ) := by
    exact_mod_cast (Nat.sum_range_choose k).symm
  rw [mul_assoc ‖L‖,mul_assoc ‖L‖,hh,Finset.sum_mul,Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) (norm_nonneg L)
  rw [iteratedFDerivWithin_of_isOpen j ho hy,iteratedFDerivWithin_of_isOpen (k-j) ho hy]
  have hj := Finset.mem_range.mp hj
  exact mul_le_mul (mul_le_mul_of_nonneg_left (ha _ (by omega)) (by positivity))
    (hb _ (by omega)) (norm_nonneg _) (by positivity)

lemma JetLoss.bilin {g : α → X → F} (h : JetLoss l V W N f x) (hg : ExpJets l V N g x)
    (hv : Tendsto V l atTop) (L : E →L[ℝ] F →L[ℝ] G) : JetLoss l V W N (fun a t => L (f a t) (g a t)) x := by
  obtain ⟨A,ha⟩ := h.size
  obtain ⟨B,_,hb⟩ := hg.common hv
  refine ⟨(h.regular.and hg.regular).mono (fun _ h => (L.contDiff.contDiffAt.comp _ h.1).clm_apply h.2),1+A+B,?_⟩
  filter_upwards [h.regular,hg.regular,ha,hb,h.nonneg,(Real.tendsto_exp_atTop.comp hv).eventually_ge_atTop (‖L‖*2^N)]
    with a hf hg ha hb hw hc k hk
  rw [add_mul,add_mul,one_mul,Real.exp_add,Real.exp_add]
  refine (bilin_bound L hf hg hk ha hb).trans ?_
  have ht : ‖L‖*2^k ≤ Real.exp (V a) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk) (norm_nonneg L)).trans hc
  calc
    _ ≤ Real.exp (V a) * (Real.exp (A*V a)*W a)* Real.exp (B*V a) := by gcongr
    _ = _ := by ring

lemma ExpJets.bilin {g : α → X → F} (h : ExpJets l V N f x) (hg : ExpJets l V N g x)
    (hv : Tendsto V l atTop) (L : E →L[ℝ] F →L[ℝ] G) : ExpJets l V N (fun a t => L (f a t) (g a t)) x :=
  ((h.loss hv).bilin hg hv L).unweighted

lemma ExpJets.linear (h : ExpJets l V N f x) (hv : Tendsto V l atTop) (L : E →L[ℝ] F) :
    ExpJets l V N (fun a => L ∘ f a) x := ((h.loss hv).linear hv L).unweighted

lemma ExpJets.diff (h : ExpJets l V (N+1) f x) (hv : Tendsto V l atTop) :
    ExpJets l V N (fun a => fderiv ℝ (f a)) x := (h.loss hv).diff.unweighted

end Hilbert16.Flags




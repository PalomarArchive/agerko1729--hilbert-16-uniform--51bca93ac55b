module

public import Hilbert16.Flags.StageSelection
public import Hilbert16.Flags.GradedOps
public import Hilbert16.Flags.ReadFrozen

@[expose] public section

/-! Local control of the interpolation by an unweighted
real jet estimate for the difference on a junction. -/

noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags
open Transfer Layout CauchyGreen
variable {N : ℕ} {f g h : ℂ → ℂ} {u : ℂ → ℝ} {z : ℂ} {A B C : ℝ} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

structure JetCap (N : ℕ) (f : ℂ → E) (z : ℂ) (M : ℝ) : Prop where
  smooth : ContDiffAt ℝ N f z
  size : ∀ k ≤ N,‖iteratedFDeriv ℝ k f z‖ ≤ M

namespace JetCap
lemma le0 {f : ℂ → E} (h : JetCap N f z A) : 0 ≤ A := (norm_nonneg _).trans (h.size N le_rfl)

lemma vanish (h : 0 ≤ A) : JetCap N (0 : ℂ → E) z A :=
  ⟨contDiffAt_const,fun _ _ => by simp only [iteratedFDeriv_zero,Pi.zero_apply,norm_zero];exact h⟩

lemma weaken {f : ℂ → E} (h : JetCap N f z A) (hB : A ≤ B) : JetCap N f z B :=
  ⟨h.smooth,fun k hk => (h.size k hk).trans hB⟩

lemma congr {f g : ℂ → E} (h : JetCap N f z A) (he : f =ᶠ[𝓝 z] g) : JetCap N g z A :=
  ⟨h.smooth.congr_of_eventuallyEq he.symm,fun k hk => by rw [← (he.iteratedFDeriv ℝ k).eq_of_nhds];exact h.size k hk⟩

lemma sub (a : JetCap N f z A) (b : JetCap N g z B) : JetCap N (f-g) z (A+B) := by
  refine ⟨a.smooth.sub b.smooth,fun k hk => ?_⟩
  rw [iteratedFDeriv_sub_apply (a.smooth.of_le (by exact_mod_cast hk)) (b.smooth.of_le (by exact_mod_cast hk))]
  exact (norm_sub_le _ _).trans (add_le_add (a.size k hk) (b.size k hk))

lemma add (a : JetCap N f z A) (b : JetCap N g z B) : JetCap N (f+g) z (A+B) := by
  refine ⟨a.smooth.add b.smooth,fun k hk => ?_⟩
  rw [iteratedFDeriv_add_apply (a.smooth.of_le (by exact_mod_cast hk)) (b.smooth.of_le (by exact_mod_cast hk))]
  exact (norm_add_le _ _).trans (add_le_add (a.size k hk) (b.size k hk))

lemma multiply (a : JetCap N u z A) (b : JetCap N f z B) : JetCap N (fun t => u t • f t) z (2^N*A*B) := by
  refine ⟨a.smooth.smul b.smooth,fun k hk => ?_⟩
  have hb (j : ℕ) (hj : j ≤ k) : ‖iteratedFDeriv ℝ j (ofReal ∘ u) z‖ ≤ A := by
    have hh := ofRealCLM.norm_iteratedFDeriv_comp_left a.smooth (by exact_mod_cast (hj.trans hk))
    rw [Complex.ofRealCLM_norm,one_mul] at hh
    exact hh.trans (a.size _ (hj.trans hk))
  have ha := Gevrey.jet_mul (ofRealCLM.contDiff.contDiffAt.comp _ a.smooth) b.smooth hk hb (fun j hj => b.size _ (hj.trans hk))
  exact ha.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) a.le0) b.le0)

lemma mix (a : JetCap N u z C) (b : JetCap N (f-h) z B) (c : JetCap N (g-h) z B) :
    JetCap N (mixture u f g - h) z (B+2^N*C*(B+B)) := by
  refine (c.add (a.multiply (b.sub c))).congr (.of_forall fun w => ?_)
  simp only [mixture,Pi.add_apply,Pi.sub_apply,sub_sub_sub_cancel_right];abel

lemma defect (h : JetCap 2 f z A) : jetNorm (dbar f) z ≤ 2*A := by
  rw [two_mul]
  exact (Layout.dbar_size h.smooth).trans (add_le_add (h.size _ one_le_two) (h.size _ le_rfl))

lemma mix_defect (a : JetCap 2 u z A) (b : JetCap 2 (f-g) z B) (hg : ContDiffAt ℝ 2 g z) :
    jetNorm (dbar (mixture u f g)) z ≤ jetNorm (dbar g) z + 8*A*B := by
  have hm := a.multiply b
  refine (dbar_jet_add hg hm.smooth).trans (add_le_add_right (hm.defect.trans_eq ?_) _)
  ring

end JetCap
variable {β : Type} {m : Filter β} {f : β → ℂ → E} {z : β → ℂ} {A : β → ℝ}

lemma GradedJets.cap (h : GradedJets m A N f z) (hb : ∀ᶠ x in m,‖f x (z x)‖ ≤ 1) :
    ∃ C ≥ (1:ℝ),∀ᶠ x in m,JetCap N (f x) (z x) (C*(A x)^N) := by
  obtain ⟨C,hC,hh⟩ := h.bound
  refine ⟨C,hC,?_⟩
  filter_upwards [h.smooth,h.large,hh,hb] with x hx ha hh hb
  refine ⟨hx,fun k hk => ?_⟩
  rcases k.eq_zero_or_pos with rfl|hu
  · rw [norm_iteratedFDeriv_zero]
    exact hb.trans (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ ha))
  exact (hh k hu hk).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha hk) (zero_le_one.trans hC))

end Hilbert16.Flags



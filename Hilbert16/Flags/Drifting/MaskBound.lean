module

public import Hilbert16.Flags.Drifting.Mask
public import Hilbert16.Flags.Drifting.Norm

@[expose] public section

/-! The cutoff and its first derivative cost only a fixed
polynomial in the first jet of the outer side. -/

noncomputable section
open Filter Set Topology
namespace Hilbert16.Flags.Layout
open CauchyGreen
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {i : Fin (n+1)} {a : α} {b : Fin (n+1) → ℂ → ℂ} {z : ℂ} {A B q : ℝ}

private lemma left_gradient (B : ℝ) (z : ℂ) : ‖fderiv ℝ (leftMask B) z‖ ≤ 2 := by
  have he := (((Complex.reCLM.hasFDerivAt (x := z)).add_const B).const_mul 2).add_const (3/2)
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w => ?_
  rw [show fderiv ℝ (leftMask B) z = _ from he.fderiv]
  change ‖2*w.re‖ ≤ 2*‖w‖
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (by norm_num)]
  exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm w) (by norm_num)

lemma BandScope.flank_gradient (h : L.BandScope a b i B A q) (hz : z ∈ L.bandOuter a b i B) :
    ‖fderiv ℝ (L.flank a b i A q) z‖ ≤ jetNorm (L.sideFn a b i A q) z := by
  have he := Complex.reCLM.hasFDerivAt.comp z ((h.regular z (envelope_closed hz)).2.differentiableAt (by norm_num)).hasFDerivAt
  refine le_trans ?_ (deriv_le_jetNorm _ _)
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w => ?_
  rw [show fderiv ℝ (L.flank a b i A q) z = _ from he.fderiv]
  exact (Complex.abs_re_le_norm _).trans ((fderiv ℝ (L.sideFn a b i A q) z).le_opNorm w)

theorem mask_bound (L : Layout f l n) : ∃ C ≥ 0,
    ∀ {a b i B A q}, L.BandScope a b i B A q → ∀ z ∈ L.bandOuter a b i B, ∀ H : ℝ,
      2 ≤ H → jetNorm (L.sideFn a b i A q) z ≤ H →
      ∀ k ≤ 1, ‖iteratedFDeriv ℝ k (L.bandMask a b i B A q) z‖ ≤ C*H^2 := by
  obtain ⟨C,hC,hh⟩ := cutoff_derivatives 1
  refine ⟨C,hC,?_⟩
  intro a b i B A q h z hz H hH he
  refine hh (h.geometry le_rfl).env_open hz (smooth_leftMask B 1).contDiffOn
    (fun _ hw => (h.flank_regular (envelope_closed hw)).contDiffWithinAt) (by linarith) ?_ ?_
  · intro j h₁ h₂
    rw [le_antisymm h₂ h₁,norm_iteratedFDeriv_one]
    exact (left_gradient B z).trans hH
  intro j h₁ h₂
  rw [le_antisymm h₂ h₁,norm_iteratedFDeriv_one]
  exact (h.flank_gradient hz).trans he

end Hilbert16.Flags.Layout

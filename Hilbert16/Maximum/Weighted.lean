module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Hilbert16.Maximum.Weights

@[expose] public section

/-!
# Weighted maximum principle (Theorem 6.8)

The estimates are in exponential form, also at zeros. The prefactor
is independent of H, of the real-ray bound, and of the additive
constant in the interior growth estimate.
-/

noncomputable section
open Complex Set Filter MeasureTheory
open scoped Topology

namespace Hilbert16.Maximum
open CauchyGreen

/-- Form of the Cauchy–Green estimate used here. -/
def Correction (c : ℝ) : Prop :=
  ∀ (Ω : Set ℂ) (F : ℂ → ℂ) (B : ℝ), IsOpen Ω → ContDiffOn ℝ 1 F Ω →
    IntegrableOn (dbar F) Ω → 0 ≤ B → (∀ z ∈ Ω, ‖dbar F z‖ ≤ B) →
    ∃ T : ℂ → ℂ, Continuous T ∧
      (∀ z, ‖T z‖ ≤ c * (B + ∫ z in Ω, ‖dbar F z‖)) ∧
      DifferentiableOn ℂ (fun z => F z - T z) Ω

theorem Correction.on_strip {c : ℝ} (hc : Correction c) (hc' : 0 ≤ c)
    {Ω : Set ℂ} {b w K : ℝ} {F : ℂ → ℂ}
    (ho : IsOpen Ω) (hw : 0 ≤ w) (hs : ∀ z ∈ Ω, b < z.re ∧ |z.im| < w/2)
    (hf : ContDiffOn ℝ 1 F Ω) (hcont : ContinuousOn F (closure Ω))
    (hK : 0 ≤ K) (hd : ∀ z ∈ Ω, ‖dbar F z‖ ≤ K * Real.exp (-z.re)) :
    ∃ V, DiffContOnCl ℂ V Ω ∧ ∀ z, ‖F z - V z‖ ≤ c * K * Real.exp (-b) * (1 + w) := by
  obtain ⟨hi,hs'⟩ := integrable_strip ho hw hs (continuousOn_dbar ho hf) hK hd
  have hsup : ∀ z ∈ Ω, ‖dbar F z‖ ≤ K * Real.exp (-b) :=
    fun z hz => (hd z hz).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (hs z hz).1.le)) hK)
  obtain ⟨T,ht,hT,hder⟩ := hc Ω F (K * Real.exp (-b)) ho hf hi (by positivity) hsup
  refine ⟨fun z => F z - T z, ⟨hder, hcont.sub ht.continuousOn⟩,fun z => ?_⟩
  dsimp only
  rw [sub_sub_cancel]
  refine (hT z).trans ?_
  calc
    _ ≤ c * (K * Real.exp (-b) + K * Real.exp (-b) * w) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hs' _) hc'
    _ = _ := by ring

private theorem growth_add {u B K : ℝ} (hu : 0 ≤ u) (hk : 0 ≤ K) :
    Real.exp (u+B) + K ≤ Real.exp (u + Real.log (Real.exp B + K)) := by
  rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity), mul_add]
  exact add_le_add_right (le_mul_of_one_le_left hk (Real.one_le_exp hu)) _

theorem Geometry.approximate {Ω : Set ℂ} {F ψ V : ℂ → ℂ} {A B K L C : ℝ}
    (D : Geometry Ω ψ) (hV : DiffContOnCl ℂ V Ω) (hK : 0 ≤ K)
    (herr : ∀ z, ‖F z - V z‖ ≤ K)
    (hA : 0 ≤ A) (hg : ∀ z ∈ Ω, ‖F z‖ ≤ Real.exp (A * Real.exp (ψ z).re + B))
    (hr : ∀ z ∈ Ω, z.im = 0 → ‖F z‖ ≤ L)
    (hC : 0 ≤ C) (hb : ∀ z ∈ frontier Ω, ‖F z‖ ≤ C)
    (z : ℂ) (hz : z ∈ Ω) : ‖F z‖ ≤ C + 2*K := by
  have he (y : ℂ) : ‖V y‖ ≤ ‖F y‖ + K := by
    have hi := norm_sub_norm_le (V y) (F y)
    rw [norm_sub_rev] at hi
    linarith [herr y]
  have hh : ‖V z‖ ≤ C + K := by
    refine D.two_bounds hV (A := A) (B := Real.log (Real.exp B + K)) (L := L + K)
      ?_ ?_ (add_nonneg hC hK) ?_ z hz
    · intro y hy
      exact ((he y).trans (add_le_add_left (hg y hy) K)).trans (growth_add (by positivity) hK)
    · exact fun y hy hi => (he y).trans (add_le_add_left (hr y hy hi) K)
    · exact fun y hy => (he y).trans (add_le_add_left (hb y hy) K)
  linarith [norm_sub_norm_le (F z) (V z), herr z]

namespace Setting
variable (S : Setting) {c C H m : ℝ}

def prefactor (c C : ℝ) : ℝ :=
  Real.exp (S.Bfront + C) + 2 * (c * S.mass C * Real.exp (-S.b) * (1 + S.w))

def RayBound (C H : ℝ) : Prop :=
  ∃ L, ∀ z ∈ S.Ω, z.im = 0 → ‖S.weighted C H 0 z‖ ≤ L

theorem norm_weighted (C H m : ℝ) (z : ℂ) : ‖S.weighted C H m z‖ =
    Real.exp (H * (S.L z).re - C * (S.Z z).re - m) * ‖S.G z‖ := by
  rw [weighted, norm_mul, S.norm_weight]

/-- Equation (6.3), for any upper bound of the boundary and defect charges. -/
theorem estimate (hc : Correction c) (hc' : 0 ≤ c) (hC : S.Cg ≤ C) (hH : 0 ≤ H)
    (hm : m ∈ upperBounds (S.charges H)) (hr : S.RayBound C H) {z : ℂ} (hz : z ∈ S.Ω) :
    ‖S.G z‖ ≤ S.prefactor c C * Real.exp (m + C * (S.Z z).re - H * (S.L z).re) := by
  have hC' := S.Cg_nonneg.trans hC
  obtain ⟨v,hv,he⟩ := hc.on_strip hc' S.isOpen S.w_nonneg S.strip (S.diff_weighted C H m)
    ((S.hol_weight C H m).continuousOn.mul S.cont) (S.mass_nonneg C)
    (fun _ hz => S.weighted_defect hC' hm hz)
  obtain ⟨L,hL⟩ := hr
  have hK : 0 ≤ c * S.mass C * Real.exp (-S.b) * (1 + S.w) := by
    have := S.mass_nonneg C
    have := S.w_nonneg
    positivity
  have hR : ∀ z ∈ S.Ω, z.im = 0 → ‖S.weighted C H m z‖ ≤ L := by
    intro w hw hy
    apply le_trans _ (hL w hw hy)
    rw [S.norm_weighted, S.norm_weighted]
    have h₀ : 0 ≤ m := hm (Or.inl (Or.inl rfl))
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (sub_le_sub_left h₀ _)) (norm_nonneg _)
  have h : ‖S.weighted C H m z‖ ≤ S.prefactor c C :=
    S.geom.approximate hv hK he (by linarith [S.Cg_nonneg])
      (fun _ hz => S.weighted_growth hC' hH hm hz) hR (Real.exp_pos _).le
      (fun _ hz => S.weighted_boundary hC hm hz) z hz
  rw [S.norm_weighted, mul_comm] at h
  rw [show m + C * (S.Z z).re - H * (S.L z).re =
    -(H * (S.L z).re - C * (S.Z z).re - m) by ring, Real.exp_neg, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.exp_pos _)).mpr h

end Setting
end Hilbert16.Maximum

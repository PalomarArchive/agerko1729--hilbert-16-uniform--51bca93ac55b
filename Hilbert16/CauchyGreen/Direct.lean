module

public import Hilbert16.CauchyGreen.Weighted
public import Hilbert16.Expansion.Targets

@[expose] public section

/-! An uncorrected cost criterion for the targets in §§6.15–6.16. -/

noncomputable section

namespace Hilbert16.CauchyGreen.Band.Bounds

open Complex Set Filter Topology Maximum Expansion

variable {P : Band} {G : ℂ → ℂ} (A : P.Bounds G) {z : ℂ} {d B : ℝ}

/-- An unnormalized budget covering both interior growth and the desired decay. -/
def charge (z : ℂ) (d : ℝ) := 8 * A.C * ((Complex.exp (P.f z)).re + 1) + 4 * max d 0 + 1

/-- Only coordinates and costs before the correction appear in the comparison at
the target and the supports. The weight in the maximum principle is chosen here. -/
theorem direct {L : Level} (hz : z ∈ P.O) (hb : P.b < z.re) (hv : G z = L.G z)
    (hr : ∀ᶠ u : ℝ in atTop, G u = L.G u ∧ (P.L u).re ≤ L.scale u)
    (hx : 16 * P.δ < (P.L z).re)
    (hl : ∀ w ∈ P.W, w.re = P.b → (P.L w).re ≤ (P.L z).re / 8)
    (hc : ∀ i w, w ∈ P.W → w ∈ A.E.support i → (P.L z).re / 8 ≤ (P.L w).re →
      2 * A.charge z d * (P.L w).re ≤ (P.L z).re * A.E.cost i w)
    (hB : A.setting.prefactor correctionConstant A.C ≤ Real.exp B) :
    Nonempty (L.Direct z d B) := by
  let x := (P.L z).re
  let X := (P.side.func z).re
  let H := A.charge z d / x
  have hδ := P.δ_nonneg
  have he : |X - x| ≤ P.δ := P.side.re_error z
  change 16 * P.δ < x at hx
  have hp : 0 < x := by linarith
  have hh : x / 2 ≤ X := by linarith [(abs_le.mp he).1]
  have hX : 0 < X := by linarith
  have hm : z ∈ P.Ω := ⟨hz, hb, hX⟩
  have hy := P.lowerZ z (P.subset_W hm)
  have hnonneg : 0 ≤ A.C * ((Complex.exp (P.f z)).re + 1) :=
    mul_nonneg A.C_nonneg (by linarith)
  have hq : 0 < A.charge z d := by unfold charge; linarith [le_max_right d 0]
  have hH : 0 < H := div_pos hq hp
  have hbudget : H * x = A.charge z d := div_mul_cancel₀ _ hp.ne'
  have hweight : A.charge z d / 2 ≤ H * X := by
    linarith [mul_le_mul_of_nonneg_left hh hH.le]
  refine ⟨⟨A.setting, H, hH, hm, hv, ?_, hX.le, ?_, ?_, ?_, ?_, hB⟩⟩
  · filter_upwards [hr] with u hu
    refine ⟨hu.1, ?_⟩
    change (P.side.func u).re ≤ L.scale u + 1
    linarith [hu.2, (abs_le.mp (P.side.re_error u)).2, P.δ_small]
  · intro w hw
    change (P.side.func w).re ≤ X / 4
    rcases P.domain.2.2.2.2 w hw with h | h
    · rw [h]; linarith
    have hleft := hl w (P.closure_W (frontier_subset_closure hw)) h
    change (P.L w).re ≤ x / 8 at hleft
    linarith [(abs_le.mp (P.side.re_error w)).2, (abs_le.mp he).1]
  · intro i w hw hi hs
    change X / 4 ≤ (P.side.func w).re at hs
    have h₁ := compare_target (ρ := 1 / 4) (by norm_num) (by norm_num) he
      (P.side.re_error w) (by linarith) (by linarith)
    have hleft : (P.L z).re / 8 ≤ (P.L w).re := by change x / 8 ≤ _; linarith [h₁.2.1]
    have hcost := hc i w (P.subset_W hw) hi hleft
    change H * (P.side.func w).re ≤ A.E.cost i w
    calc
      _ ≤ H * (2 * (P.L w).re) := mul_le_mul_of_nonneg_left h₁.2.2 hH.le
      _ = (2 * A.charge z d * (P.L w).re) / x := by unfold H; ring
      _ ≤ _ := (div_le_iff₀ hp).mpr (by rw [mul_comm (A.E.cost i w)]; exact hcost)
  · change A.C * (P.scale.func z).re ≤ H * X / 4
    have hs := (abs_le.mp (P.scale.re_error z)).2
    simp only [Function.comp_apply] at hs
    have h' : (P.scale.func z).re ≤ (Complex.exp (P.f z)).re + 1 := by linarith [P.δ_small]
    unfold charge at hweight
    linarith [mul_le_mul_of_nonneg_left h' A.C_nonneg, le_max_right d 0]
  · change d ≤ H * X / 2
    unfold charge at hweight
    linarith [le_max_left d 0]

end Hilbert16.CauchyGreen.Band.Bounds

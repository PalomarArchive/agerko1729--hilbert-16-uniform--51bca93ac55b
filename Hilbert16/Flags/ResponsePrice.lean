module

public import Hilbert16.Flags.ResponseFreeze

@[expose] public section

/-! At a transition, the reciprocal imaginary height
is allowed to be subexponential in the real parent height. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Spectrum TrialSegment Implicit
variable {W V ι : Type}

open Layout Transfer
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y]
    (bg : Fin (n+1) → Y → ℂ) (i : Fin (n+1)) (P : Probe (Point n Y))
    (F : Point n Y → ℂ) (H : RowFormula n Y)

abbrev HeightBound (t : P.I → ℂ) := Rate P.l (Complex.re ∘ P.z) 0 (fun j => |(t j).im|⁻¹)

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y] in
theorem price_bound {t : P.I → ℂ} (h : HeightBound P t) (C : ℝ) :
    Rate P.l (Complex.re ∘ P.z) 0 (fun j => Real.exp (C*costHeight i (t j))) := by
  by_cases hi : i = Fin.last n
  · simpa [costHeight,hi] using Rate.const P.large (1:ℝ)
  let A := max C 1
  have ha : 0 < A := lt_of_lt_of_le one_pos (le_max_right _ _)
  have ht := (Rate.const P.large (1:ℝ)).add h P.large
  intro b hb
  filter_upwards [ht (b/A) (div_neg_of_neg_of_pos hb ha)] with j hj
  let q := 1+|(t j).im|⁻¹
  have hq : 1 ≤ q := le_add_of_nonneg_right (by positivity)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _),Real.exp_le_exp,costHeight,ite_eq_right hi]
  change ‖q‖ ≤ _ at hj
  rw [Real.norm_of_nonneg (zero_le_one.trans hq),← Real.log_le_iff_le_exp (one_pos.trans_le hq)] at hj
  refine (mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.log_nonneg hq)).trans ?_
  calc
    _ ≤ A * (-(b/A) * (P.z j).re) := mul_le_mul_of_nonneg_left hj ha.le
    _ = _ := by dsimp only [comp_apply];field_simp

variable {L bg i P F H} {t : P.I → ℂ}
omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y] in
theorem Lag.price (h : Lag L i P) (hh : HeightBound P t) (C : ℝ)
    (hi : ∀ᶠ j in P.l,0 ≤ height i (P.point j)) :
    Rate P.l (Complex.re ∘ P.z) 0 (fun j => Real.exp (jetPrice i (P.point j) (t j) C * (1+height i (P.point j)))) := by
  have hv := (h.growth C).product (price_bound i P hh C)
    (v := fun j => Real.exp (C*(1+height i (P.point j))) * Real.exp (C*costHeight i (t j)))
    (.of_forall fun _ => norm_mul_le _ _)
  rw [zero_add] at hv
  refine hv.congr ?_
  filter_upwards [hi] with j hj
  rw [← Real.exp_add]
  change Real.exp _ = Real.exp (C * (1+costHeight i (t j)/(1+height i (P.point j))) * (1+height i (P.point j)))
  have he : 1+height i (P.point j) ≠ 0 := by linarith
  congr 1; field_simp

omit [NormedSpace ℂ Y] in
lemma size_nonneg (k : ℕ) (f : Point n Y → ℂ) (z : Point n Y) : 0 ≤ jetSize k f z := by
  unfold jetSize; positivity

theorem Lag.measured (h : Lag L i P) (hh : HeightBound P t) (hi : ∀ᶠ j in P.l,0 ≤ height i (P.point j))
    (hf : ∀ N, ∃ r > 0, ∃ C, ∀ᶠ j in P.l, L.FrozenAt bg i F H N r (jetPrice i (P.point j) (t j) C) (P.point j)) :
    Measured L bg i P F H := by
  refine ⟨fun N => ?_,fun N => ?_,fun N a b _ => ?_⟩
  · obtain ⟨r,_,C,hC⟩ := hf N
    exact hC.mono fun _ h => ⟨_,_,h⟩
  · obtain ⟨r,_,C,hC⟩ := hf N
    refine (h.price hh C hi).of_le ?_
    filter_upwards [hC] with j hj
    rw [Real.norm_of_nonneg (size_nonneg ..),Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact hj.growth
  obtain ⟨r,hr,C,hC⟩ := hf N
  filter_upwards [hC,h.defect r hr b] with j hj hk
  rw [Real.norm_of_nonneg (size_nonneg ..)]
  exact hk _ hj.error


end Hilbert16.Flags.Response

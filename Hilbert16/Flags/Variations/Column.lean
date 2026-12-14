module

public import Hilbert16.Flags.Variations.Surplus
public import Hilbert16.Flags.BandComposition

@[expose] public section

/-! On ordinary complex vectors, a real-linear form can be replaced
by the complex-linear form with the same coordinate columns. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Implicit Layout Transfer
open scoped Classical
variable {α κ ι : Type} [Fintype ι] {f : Frame α} {m : Filter α} {n : ℕ}
    {L : Layout f m n} {i : Fin (n+1)} {l : Filter (κ × ℝ)} {U : κ × ℝ → ℝ}
    {bg : Fin (n+1) → (ι → ℂ) → ℂ} {γ : κ → ℝ → Point n (ι → ℂ)}
    {place : κ × ℝ → ℂ} {H : Site L i (uncurry γ) place l} {y : ι → ℂ}
    {F : Point n (ι → ℂ) → ℂ} {S : RowFormula n (ι → ℂ)}
local notation "Y" => (ι → ℂ)
local notation "X" => Point n (ι → ℂ)

def columns (A : X →L[ℝ] ℂ) (v : Y) := ∑ k,v k*A (0,Pi.single k 1)

lemma columns_complex (B : X →L[ℂ] ℂ) (v : Y) :
    columns (B.restrictScalars ℝ) v = B (0,v) := by
  have he := CauchyGreen.eval_complex (B.comp (.inr ℂ _ _)) v
  change B (0,v) = ∑ k,B (0,Pi.single k 1)*v k at he
  rw [he];exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma columns_bound (A : X →L[ℝ] ℂ) (v : Y) :
    ‖columns A v‖ ≤ (Fintype.card ι:ℝ)*‖A‖*‖v‖ := by
  have h (k : ι) : ‖A (0,Pi.single k 1)‖ ≤ ‖A‖ := by
    simpa [Prod.norm_def,Pi.norm_single] using A.le_opNorm (0,Pi.single k 1)
  calc
    _ ≤ ∑ k,‖v k*A (0,Pi.single k 1)‖ := norm_sum_le ..
    _ ≤ ∑ _k : ι,‖v‖*‖A‖ := Finset.sum_le_sum fun k _ =>
      (norm_mul_le ..).trans (mul_le_mul (norm_le_pi_norm v k) (h k) (norm_nonneg _) (norm_nonneg _))
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul];ring

lemma columns_gap (A : X →L[ℝ] ℂ) (B : X →L[ℂ] ℂ) (v : Y) :
    ‖A (0,v) - columns A v‖ ≤ (1 + Fintype.card ι)*‖A - B.restrictScalars ℝ‖*‖v‖ := by
  let C := A-B.restrictScalars ℝ
  have h : columns C v = columns A v - columns (B.restrictScalars ℝ) v := by
    simp only [columns,C,sub_apply,mul_sub,Finset.sum_sub_distrib]
  have he : A (0,v) - columns A v = C (0,v) - columns C v := by
    rw [h,columns_complex]
    change _ = (A (0,v)-B (0,v)) - (columns A v - B (0,v))
    abel
  have hd : ‖C (0,v)‖ ≤ ‖C‖*‖v‖ := by simpa [Prod.norm_def] using C.le_opNorm (0,v)
  rw [he]
  exact ((norm_sub_le ..).trans (add_le_add hd (columns_bound C v))).trans_eq (by unfold C; ring)

end Hilbert16.Flags.Response


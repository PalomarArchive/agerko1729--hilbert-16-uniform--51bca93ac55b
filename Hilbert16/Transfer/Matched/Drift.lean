module

public import Hilbert16.Transfer.Matched.Root
public import Hilbert16.Transfer.Slow.Difference

@[expose] public section

/-! Control of the modified root coordinate and attenuation. -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour
variable {e : Bool} {C d κ : ℝ} {v : Site} (h : Admissible e C v)

open Transfer.Sector.Root
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] {p : P} {n : ℕ} {E : Profile n}
  {up : Bool} {U : Mesh (Fin n)} {f : Phase P (Amps n) → ℂ} {R : ℝ} {x : Input P n}

def totalG (F : Source U p f) (κ : ℝ) :=
  (F.scene.rows .value true).err κ + (F.scene.rows .integral true).err κ
def upperG (F : Source U p f) := 2*(boundG F+1)

structure WindowG (F : Source U p f) (κ : ℝ) : Prop where
  value : 8 ≤ (F.scene.rows .value true).pitch*κ
  integral : 8 ≤ (F.scene.rows .integral true).pitch*κ
  small : totalG F κ ≤ 1/100

lemma attenuation {z w a b : ℂ} {M t : ℝ} (hz : ‖z‖≤M) (hw : ‖w‖≤M)
    (hd : ‖z-w‖≤2*t) (ha : ‖a‖≤2) (hb : ‖a-b‖≤t) :
    ‖Complex.exp z*a-Complex.exp w*b‖ ≤ 5*Real.exp M*t := by
  have he := (Transfer.Slow.exp_lip hz hw).trans (mul_le_mul_of_nonneg_left hd (Real.exp_pos M).le)
  have hu : ‖Complex.exp w‖ ≤ Real.exp M := by
    rw [Complex.norm_exp,Real.exp_le_exp]; exact (Complex.re_le_norm _).trans hw
  have ht : 0 ≤ t := (norm_nonneg _).trans hb
  rw [show Complex.exp z*a-Complex.exp w*b=(Complex.exp z-Complex.exp w)*a+Complex.exp w*(a-b) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  linarith [mul_le_mul he ha (norm_nonneg _) (by positivity),mul_le_mul hu hb (norm_nonneg _) (by positivity)]

namespace Regular
variable {F : Source U p f} (H : Regular F E up e C R κ x) {Z : ℝ → ℂ} {a z : ℂ}
include H
variable (W : WindowG F κ)
include W

lemma match_spot (out : Bool) (hz : ‖z‖ ≤ 1) : ‖mspot F e κ x out z-spot F e κ x out z‖ ≤ totalG F κ := by
  rw [spot_eq]
  exact (H.match_pie out .value W.value (by linarith)).trans
    (le_add_of_nonneg_right ((F.scene.rows .integral true).err_pos κ).le)

lemma shift_bias (out : Bool) : ‖mbias F e κ x out-bias F e κ x out‖ ≤ totalG F κ :=
  (H.match_bias out W.integral).trans (le_add_of_nonneg_left ((F.scene.rows .value true).err_pos κ).le)

theorem mnear (out : Bool) : Transfer.Sector.LogCircle.Near (mspot F e κ x out) := by
  refine ⟨fun _ hz => H.mpie_hol out .value (by linarith),fun z hz => ?_⟩
  exact (norm_sub_le_norm_sub_add_norm_sub _ (spot F e κ x out z) _).trans
    (by linarith [H.match_spot W out hz,H.deviation out hz,W.small])

lemma size_spot (out : Bool) (hz : ‖z‖ ≤ 1) : ‖mspot F e κ x out z‖ ≤ 2 := by
  have he := H.mnear W out
  linarith [he.small z hz,norm_sub_norm_le (mspot F e κ x out z) z]

lemma size_bias (out : Bool) : ‖mbias F e κ x out‖ ≤ boundG F+1 := by
  linarith [norm_sub_norm_le (mbias F e κ x out) (bias F e κ x out),H.shift_bias W out,H.bias_le out,W.small]

lemma size_phase : ‖mbias F e κ x up-mbias F e κ x (!up)‖ ≤ upperG F :=
  (norm_sub_le _ _).trans (by unfold upperG; linarith [H.size_bias W up,H.size_bias W (!up)])

lemma size_load (ha : ‖a‖ ≤ R) : ‖mloadG F up e κ x a‖ ≤ 2*Real.exp (upperG F) := by
  rw [mloadG,norm_mul,Complex.norm_exp,mul_comm 2]
  exact mul_le_mul (Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (H.size_phase W)))
    (H.size_spot W (!up) (H.scaled ha)) (norm_nonneg _) (Real.exp_pos _).le

lemma match_load (ha : ‖a‖ ≤ R) :
    ‖mloadG F up e κ x a-loadG F up e κ x a‖ ≤ 5*Real.exp (upperG F)*totalG F κ := by
  have hu := H.scaled ha
  refine attenuation (H.size_phase W) ((norm_sub_le _ _).trans ?_) ?_
    (H.size_spot W (!up) hu) (H.match_spot W (!up) hu)
  · unfold upperG; linarith [H.bias_le up,H.bias_le (!up)]
  rw [sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans (by linarith [H.shift_bias W up,H.shift_bias W (!up)])

end Regular
end Hilbert16.Interior.Contour


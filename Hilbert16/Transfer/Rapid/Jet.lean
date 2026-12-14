module

public import Hilbert16.Transfer.Rapid.Narrow
public import Hilbert16.Transfer.Gevrey.Bounds

@[expose] public section

/-! Gevrey bounds in the small reciprocal slope of a rapidly
damped equation. The slow degree enters only the prefactor. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type*}
open scoped Classical
namespace Rapid
variable {L : Letters I} {ω : ℝ} {j i m n : ℕ}
open Residue
variable {δ B : ℝ} {N : ℕ} {u : Charge}
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {J : Set Y} {F : Family L J} {y : Y} {C d A T : ℝ} {w : List I}
namespace Scheme
variable (P : Scheme F ω)
include P

open Slow

def mult (i j : ℕ) := rate ω 1 i^(j+1)*Real.exp P.e
def speed := 32/P.e
def budget (i j : ℕ) := P.mult i j * ∑' w,F.B.weightOf w

lemma speed_pos : 0 < P.speed := div_pos (by norm_num) P.room
lemma rate_pos (i) : 0 < rate ω 1 i := zero_lt_one.trans_le (rate_one P.pos one_pos le_rfl i)
lemma mult_pos (i j) : 0 < P.mult i j := mul_pos (pow_pos (P.rate_pos i) _) (Real.exp_pos _)
lemma budget_pos (i j) : 0 ≤ P.budget i j := mul_nonneg (P.mult_pos i j).le (tsum_nonneg F.B.wpos)
lemma upper_pos (i j w) : 0 < P.upper i j w := mul_pos (pow_pos (P.rate_pos i) _) (P.weight_pos _)

def jetWord (i j m d : ℕ) (w : List I) (y : Y) := F.amp w y * Taylor.term (P.filled i j m w) d
def jet (i j m d : ℕ) (y : Y) := ∑' w,P.jetWord i j m d w y

lemma moment (hy : y ∈ J) (w : List I) (d : ℕ) :
    ‖F.amp w y‖ * P.weight w * width L w^d ≤
      (Real.exp P.e * (d.factorial/P.e^d)) * F.B.weightOf w := by
  have hp := P.weight_pos w
  have he := P.room
  have ht := Real.pow_div_factorial_le_exp (P.e*width L w) (mul_nonneg he.le (zero_le_one.trans (P.extent w).1)) d
  have hv : width L w^d ≤ Real.exp (P.e*width L w) * (d.factorial/P.e^d) := by
    rw [← mul_div_assoc,le_div_iff₀ (pow_pos he _),mul_comm]
    rw [mul_pow,div_le_iff₀ (by positivity)] at ht
    exact ht
  refine (mul_le_mul_of_nonneg_left hv (by positivity)).trans ?_
  rw [← mul_assoc,mul_right_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_right (P.boosted hy _) (by positivity)

lemma cost_jet (hy : y ∈ J) (i j d : ℕ) (w : List I) :
    ‖F.amp w y‖ * P.upper i j w * (4/P.disc w)^d ≤
      Gevrey.major (P.mult i j) P.speed d * F.B.weightOf w := by
  have hp := P.rate_pos i
  have ht := mul_le_mul_of_nonneg_left (P.moment hy w d) (show 0 ≤ rate ω 1 i^(j+1) * 32^d by positivity)
  have he : 4/P.disc w = 32*width L w := by rw [disc,div_div_eq_mul_div]; ring
  rw [he]
  unfold upper Gevrey.major mult speed
  convert ht using 1 <;> simp only [div_pow,mul_pow] <;> ring

lemma filled_sum (hy : y ∈ J) (i j m : ℕ) (hc : 4 ≤ |(c⁻¹).im|) :
    HasSum (fun w => F.amp w y*P.filled i j m w c) (P.piece i j m (c,y)) := by
  have hn : c ≠ 0 := by rintro rfl; norm_num at hc
  have h := (P.pole_sum (s := (label ω i j,m)) hy
    (fun w => P.clear_guard (separate_im hc _ _) i j)).div_const (m.factorial:ℂ)
  simpa only [filled,Taylor.fill_eq hn,atom,piece,Family.poleTerm,mul_div_assoc] using h

lemma jetWord_bound (hy : y ∈ J) (i m j d : ℕ) (w : List I) :
    ‖P.jetWord i m j d w y‖ ≤ Gevrey.major (P.mult i m) (P.speed) d * F.B.weightOf w := by
  have hp := P.upper_pos i m w
  have hr := P.disc_pos (w := w)
  rw [jetWord,norm_mul]
  refine (mul_le_mul_of_nonneg_left ((P.filled_disc i m j w).coefficient d) (norm_nonneg _)).trans ?_
  refine le_trans ?_ (P.cost_jet hy i m d w)
  rw [div_pow,← mul_div_assoc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4))

lemma jet_sum (hy : y ∈ J) (i m j d : ℕ) :
    HasSum (fun w => P.jetWord i m j d w y) (P.jet i m j d y) :=
  ((F.B.summable.mul_left _).of_norm_bounded (P.jetWord_bound hy i m j d)).hasSum

lemma jet_bound (hy : y ∈ J) (i m j d : ℕ) : ‖P.jet i m j d y‖ ≤ Gevrey.major (P.budget i m) (P.speed) d := by
  refine ((P.jet_sum hy i m j d).norm_le_of_bounded (F.B.summable.hasSum.mul_left _) (P.jetWord_bound hy i m j d)).trans_eq ?_
  unfold Gevrey.major budget; ring

lemma jet_hol (i m j d : ℕ) : AnalyticOnNhd ℂ (P.jet i m j d) J :=
  AnalyticSeries.on_open F.openJ (F.B.summable.mul_left _)
    (fun w _ hy => (F.amp_hol hy w).mul analyticAt_const) (fun w _ hy => P.jetWord_bound hy i m j d w)

theorem jet_error (hy : y ∈ J) (i m j d : ℕ) (hc : 4 ≤ |(c⁻¹).im|) :
    ‖P.piece i m j (c,y) - ∑ k ∈ Finset.range d,P.jet i m j k y*c^k‖ ≤
      Gevrey.major (2*P.budget i m) (P.speed*‖c‖) d := by
  have ha := (P.filled_sum hy i m j hc).sub
    (hasSum_sum (s := Finset.range d) (fun k _ => (P.jet_sum hy i m j k).mul_right (c^k)))
  refine (ha.norm_le_of_bounded (F.B.summable.hasSum.mul_left (Gevrey.major (2*P.mult i m) (P.speed*‖c‖) d)) ?_).trans_eq ?_
  · intro w
    have hb := (P.filled_disc i m j w).globally (P.filled_vertical hc i m j w) d
    simp only [jetWord,mul_assoc,← Finset.mul_sum,← mul_sub,norm_mul]
    refine (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans ?_
    have hu := mul_le_mul_of_nonneg_right (P.cost_jet hy i m d w) (show 0 ≤ 2*‖c‖^d by positivity)
    convert hu using 1 <;> simp only [Gevrey.major,mul_pow,div_pow] <;> ring
  unfold Gevrey.major budget; ring

end Scheme
end Rapid
end Hilbert16.Transfer.Cluster


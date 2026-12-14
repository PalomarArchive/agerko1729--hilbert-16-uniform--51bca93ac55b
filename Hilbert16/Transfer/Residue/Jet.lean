module

public import Hilbert16.Transfer.Residue.Moment
public import Hilbert16.Transfer.Gevrey.Bounds

@[expose] public section

/-! Coefficient functions for a fixed opposite charge. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type*}
open scoped Classical
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {L : Letters I} {J : Set Y}
namespace Family
open Residue
variable (F : Family L J) {y : Y} {s : Node}
namespace Small
variable {F} {R : Grid} (h : F.Small R) {H B T δ : ℝ} {n i j m : ℕ}
include h
open Slow
variable {e : ℝ}

def mult (_h : F.Small R) (n : ℕ) (e : ℝ) := R.factor n^n * Real.exp (e*(1+|L.damp.2|))
def speed (_h : F.Small R) (e : ℝ) := 4/(R.unit * e)
def total (n : ℕ) (e : ℝ) := h.mult n e * ∑' w,F.B.weightOf w

lemma mult_pos (n) (e) : 0 < h.mult n e :=
  mul_pos (pow_pos (zero_lt_one.trans_le (le_max_left _ _)) _) (Real.exp_pos _)

lemma total_pos (n) (e) : 0 ≤ h.total n e := mul_nonneg (h.mult_pos n e).le (tsum_nonneg F.B.wpos)

def jetWord (n i m j d : ℕ) (w : List I) (y : Y) := F.amp w y * Taylor.term (h.filled n i m j w) d
def jet (n i m j d : ℕ) (y : Y) := ∑' w,h.jetWord n i m j d w y

variable (he : F.Reach e)
include he

lemma speed_pos : 0 < h.speed e := div_pos (by norm_num) (mul_pos R.unit_pos he.pos)

lemma cost_jet (hy : y ∈ J) (n d : ℕ) (w : List I) :
    ‖F.amp w y‖ * h.massBound n w * (4 / R.disc L w)^d ≤
      Gevrey.major (h.mult n e) (h.speed e) d * F.B.weightOf w := by
  have hp : 0 ≤ R.factor n := zero_le_one.trans (le_max_left _ _)
  have hr := R.unit_pos
  have ht := mul_le_mul_of_nonneg_left (he.moment hy w d) (show 0 ≤ R.factor n^n * (4/R.unit)^d by positivity)
  unfold massBound Grid.disc Gevrey.major mult speed
  rw [div_div_eq_mul_div]
  convert ht using 1 <;> simp only [div_pow,mul_pow] <;> ring

variable (hi : R.ω*i ≤ F.A*n)
include hi

lemma jetWord_bound (hy : y ∈ J) (m j d : ℕ) (w : List I) :
    ‖h.jetWord n i m j d w y‖ ≤ Gevrey.major (h.mult n e) (h.speed e) d * F.B.weightOf w := by
  have hp := h.massBound_pos n w
  have hr := R.disc_pos L w
  rw [jetWord,norm_mul]
  refine (mul_le_mul_of_nonneg_left ((h.filled_disc hi m j w).coefficient d) (norm_nonneg _)).trans ?_
  refine le_trans ?_ (h.cost_jet he hy n d w)
  rw [div_pow,← mul_div_assoc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4))

lemma jet_sum (hy : y ∈ J) (m j d : ℕ) :
    HasSum (fun w => h.jetWord n i m j d w y) (h.jet n i m j d y) :=
  ((F.B.summable.mul_left _).of_norm_bounded (h.jetWord_bound he hi hy m j d)).hasSum

lemma jet_bound (hy : y ∈ J) (m j d : ℕ) : ‖h.jet n i m j d y‖ ≤ Gevrey.major (h.total n e) (h.speed e) d := by
  refine ((h.jet_sum he hi hy m j d).norm_le_of_bounded (F.B.summable.hasSum.mul_left _) (h.jetWord_bound he hi hy m j d)).trans_eq ?_
  unfold Gevrey.major total; ring

lemma jet_hol (m j d : ℕ) : AnalyticOnNhd ℂ (h.jet n i m j d) J :=
  AnalyticSeries.on_open F.openJ (F.B.summable.mul_left _)
    (fun w _ hy => (F.amp_hol hy w).mul analyticAt_const) (fun w _ hy => h.jetWord_bound he hi hy m j d w)

theorem jet_error (hy : y ∈ J) (m j d : ℕ) (hc : c ≠ 0) (ho : ‖c‖ ≤ 1) (hv : Grid.vertical c) :
    ‖c^n*h.piece i m j (c,y) - ∑ k ∈ Finset.range d,h.jet n i m j k y*c^k‖ ≤
      Gevrey.major (2*h.total n e) (h.speed e*‖c‖) d := by
  have ha := (h.filled_sum hi hy m j hc ho hv).sub
    (hasSum_sum (s := Finset.range d) (fun k _ => (h.jet_sum he hi hy m j k).mul_right (c^k)))
  refine (ha.norm_le_of_bounded (F.B.summable.hasSum.mul_left (Gevrey.major (2*h.mult n e) (h.speed e*‖c‖) d)) ?_).trans_eq ?_
  · intro w
    have hb := (h.filled_disc hi m j w).globally (h.filled_vertical hi m j w hc ho hv) d
    simp only [jetWord,mul_assoc,← Finset.mul_sum,← mul_sub,norm_mul]
    refine (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans ?_
    have hu := mul_le_mul_of_nonneg_right (h.cost_jet he hy n d w) (show 0 ≤ 2*‖c‖^d by positivity)
    convert hu using 1 <;> simp only [Gevrey.major,mul_pow,div_pow] <;> ring
  unfold Gevrey.major total; ring

end Small
end Family
end Hilbert16.Transfer.Cluster


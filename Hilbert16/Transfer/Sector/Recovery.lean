module

public import Mathlib.Analysis.Complex.RemovableSingularity
public import Hilbert16.Transfer.Sector.LinearLog

@[expose] public section

/-! A holomorphic near-identity coordinate recovers small
arguments by a single logarithmic reading. -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Transfer.Sector.LogCircle
variable {f g : ℂ → ℂ} {x y v z a : ℂ} {B : ℝ}

def trace (f : ℂ → ℂ) (a z : ℂ) := Complex.log ((f z-a)/z)
def solve (f : ℂ → ℂ) (a : ℂ) := integral (trace f a)

structure Near (f : ℂ → ℂ) : Prop where
  hol : ∀ z, ‖z‖ ≤ 1 → AnalyticAt ℂ f z
  small : ∀ z, ‖z‖ ≤ 1 → ‖f z-z‖ ≤ 1/50

lemma rim_size (hz : z ∈ rim) : ‖z‖ ≤ 1 := by linarith [rim_norm hz]

namespace Near
variable (h : Near f)
include h

lemma room (hv : ‖v‖ ≤ 1/8) : ‖f v‖ ≤ 1/6 :=
  by linarith [h.small v (by linarith),norm_sub_norm_le (f v) v]
lemma rim_far (hz : z∈rim) : 2/5 ≤ ‖f z‖ := by
  have ht := norm_sub_norm_le z (f z)
  rw [norm_sub_rev] at ht
  linarith [h.small z (rim_size hz),rim_norm hz]
lemma near (ha : ‖a‖ ≤ 1/6) (hz : z ∈ rim) : ‖(f z-a)/z-1‖ ≤ 1/2 := by
  rw [show (f z-a)/z-1=((f z-z)-a)/z by field_simp [rim_ne hz]; ring,norm_div,rim_norm hz]
  linarith [norm_sub_le (f z-z) a,h.small z (rim_size hz)]

lemma cont (ha : ‖a‖ ≤ 1/6) : ContinuousOn (trace f a) rim := by
  intro z hz
  have ht := right ((h.near ha hz).trans_lt (by norm_num))
  exact ((((h.hol z (rim_size hz)).sub analyticAt_const).div analyticAt_id (rim_ne hz)).clog
    (.inl ht)).continuousAt.continuousWithinAt

lemma lips (hx : ‖x‖ ≤ 1/6) (hy : ‖y‖ ≤ 1/6) : ‖solve f x-solve f y‖ ≤ 2*‖x-y‖ := by
  rw [solve,solve,← sub (h.cont hx) (h.cont hy)]
  refine (bound (B:=4*‖x-y‖) ?_).trans_eq (by ring)
  intro z hz
  refine (lipschitz (h.near hx hz) (h.near hy hz)).trans_eq ?_
  rw [← sub_div,show (f z-x)-(f z-y)=y-x by ring,norm_div,norm_sub_rev,rim_norm hz]
  ring

def remainder (f : ℂ → ℂ) (v z : ℂ) := 1+dslope (fun x => f x-x) v z

lemma divided (hv : ‖v‖ ≤ 1/8) (hz : ‖z‖ ≤ 1/2) :
    DifferentiableAt ℂ (remainder f v) z ∧ ‖remainder f v z-1‖<1 := by
  let g := fun z => f z-z
  have hi : z ∈ ball v (3/4) := by rw [mem_ball,dist_eq_norm]; linarith [norm_sub_le z v]
  have he (w : ℂ) (hw : w ∈ ball v (3/4)) : ‖w‖ ≤ 1 := by
    rw [mem_ball,dist_eq_norm] at hw; linarith [norm_sub_norm_le w v]
  have hg : DifferentiableOn ℂ g (ball v (3/4)) :=
    fun w hw => ((h.hol w (he w hw)).sub analyticAt_id).differentiableAt.differentiableWithinAt
  have hm : MapsTo g (ball v (3/4)) (closedBall (g v) (1/10)) := by
    intro w hw
    rw [mem_closedBall,dist_eq_norm]
    refine (norm_sub_le _ _).trans ?_
    unfold g; linarith [h.small w (he w hw),h.small v (by linarith)]
  have hd := (Complex.differentiableOn_dslope (ball_mem_nhds v (by norm_num : (0:ℝ)<3/4))).mpr hg
  refine ⟨(hd.differentiableAt (isOpen_ball.mem_nhds hi)).const_add 1,?_⟩
  rw [remainder,add_sub_cancel_left]
  exact (Complex.norm_dslope_le_div_of_mapsTo_ball hg hm hi).trans_lt (by norm_num)

theorem identity (hv : ‖v‖ ≤ 1/8) : solve f (f v) = v := by
  let g := fun z => Complex.log (remainder f v z)
  have hd (z : ℂ) (hz : z ∈ closedBall (0:ℂ) (1/2)) : DifferentiableAt ℂ g z := by
    obtain ⟨ha,hb⟩ := h.divided hv (mem_closedBall_zero_iff.mp hz)
    exact ha.clog (.inl (right hb))
  have hc : ContinuousOn g rim :=
    fun z hz => (hd z (sphere_subset_closedBall hz)).continuousAt.continuousWithinAt
  have he : integral g = 0 := by
    have hu : DiffContOnCl ℂ g (ball (0:ℂ) (1/2)) :=
      ⟨fun z hz => (hd z (ball_subset_closedBall hz)).differentiableWithinAt,
       fun z hz => (hd z (closure_ball_subset_closedBall hz)).continuousAt.continuousWithinAt⟩
    rw [integral,hu.circleIntegral_eq_zero (by norm_num),mul_zero,neg_zero]
  unfold solve
  trans integral (fun z => Complex.log (linear v z)+g z)
  · refine eq (fun z hz => ?_)
    have hn : z ≠ v := by intro he; subst z; linarith [rim_norm hz]
    have hm := (h.divided hv (rim_norm hz).le).2
    unfold g trace
    rw [← log_product ((linear_small hv hz).trans_lt (by norm_num)) hm,linear,remainder,dslope_of_ne _ hn,slope_def_module,smul_eq_mul]
    congr 1
    field_simp [rim_ne hz,sub_ne_zero.mpr hn]
    ring
  rw [add (linear_cont hv) hc,he,linear_integral hv,add_zero]

theorem recovery (hv : ‖v‖ ≤ 1/8) (ha : ‖a‖ ≤ 1/6) : ‖v-solve f a‖ ≤ 2*‖f v-a‖ := by
  simpa only [h.identity hv] using h.lips (h.room hv) ha

end Near
end Hilbert16.Transfer.Sector.LogCircle

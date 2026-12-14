module

public import Hilbert16.Interior.SceneLine
public import Hilbert16.Interior.SceneCollect
public import Hilbert16.Interior.SceneUnweighted

@[expose] public section

/-!
# The annulus at comparable gain

Subtracting the leading affine logarithmic state leaves
a bounded variable. The limiting profile field is an
exponential minus a constant, with nonzero derivative.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene.Sheet
open Diagonal Dulac

variable {d : ℕ} {U : Generic (RegularField d)} (A : Sheet U)

def repr (a : RegularField d) := Collect.initial A.r A.β A.slopeAt (A.a a) (A.intercept a)
def times := Collect.exponents A.r A.β A.slopeAt

def kernel (w : Space (Space A.Q.X A.n) A.n × ℝ) :=
  Real.exp ((A.k:ℝ)*w.2)*A.f (Collect.recover A.β w) - (A.slopeAt:ℝ)

theorem reg_kernel (y : ℝ) : AnalyticAt ℝ A.kernel (((A.point,0),0),y) :=
  ((analyticAt_const.mul analyticAt_snd).rexp'.mul
    (A.analytic.comp_of_eq (Collect.analytic_recover A.β _) (Collect.anchor ..))).sub analyticAt_const

theorem simple_kernel (hk : A.k ≠ 0) (y : ℝ) : Root.slope A.kernel (((A.point,0),0),y) ≠ 0 := by
  have he : (fun z => A.kernel (((A.point,0),0),z)) =
      fun z => Real.exp ((A.k:ℝ)*z)*A.f (A.point,0)-(A.slopeAt:ℝ) := by ext; simp [kernel,Collect.anchor]
  have hd := (((((hasDerivAt_id' y).const_mul (A.k:ℝ)).exp).mul_const (A.f (A.point,0))).sub_const (A.slopeAt:ℝ)).deriv
  unfold Root.slope
  rw [he,hd,mul_one]
  exact mul_ne_zero (mul_ne_zero (Real.exp_ne_zero _) (by exact_mod_cast hk)) A.active

theorem collect (x) : Damping.arg A.times A.repr A.t x =
    Collect.extract A.r A.β A.slopeAt (Collect.slide A.β (A.current x) (-A.deviation x)) :=
  Collect.gather _ _ _ _ _ _ _ _ rfl

theorem comparable (hk : A.k ≠ 0) {l : ℝ} (hl : 0 < l) (hp : Tendsto A.price U.tested (𝓝 l)) : covered U := by
  have hs := A.deviation_limit hk hl hp
  have hF : LocalFrame U A.t A.deviation A.dir := A.frame.residual _ _ A.smooth
  have hL : Tendsto (Damping.arg A.times A.repr A.t) U.tested (𝓝 ((A.point,0),0)) :=
    (Collect.limit A.r A.β A.slopeAt A.limit hs).congr' (.of_forall fun x => (A.collect x).symm)
  refine hF.unweighted (Collect.nonzero A.r A.β A.slopeAt) hL hs ?_ ?_ (A.reg_kernel _) (.inr (A.simple_kernel hk _))
  · exact A.smooth.mono fun _ h => ⟨h.1,h.1.residual _ _ h.2⟩
  filter_upwards [A.motion,A.price_eq hk,A.smooth] with x h he hs
  change speed A.deviation x _ = A.kernel (Damping.arg A.times A.repr A.t x,A.deviation x)*_
  rw [kernel,collect,Collect.recover_slide,← he]
  change speed A.v x _ = A.price x*A.f (A.current x)*speed A.t x _ at h
  unfold deviation
  rw [speed_residual _ _ hs.1 hs.2,h]
  ring

end Hilbert16.Interior.Scene.Sheet


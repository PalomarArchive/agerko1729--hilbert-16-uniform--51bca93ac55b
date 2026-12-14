module

public import Hilbert16.Interior.SceneInner

@[expose] public section

/-! # The scalar equation in an inner monomial box -/

noncomputable section
open Set Filter
open scoped Topology ComplexConjugate
namespace Hilbert16.Interior.Scene.Field
open Scalar Dulac

variable {α : Type} {U : Generic α} {m : ℕ} (A : Field U m)
  {b : ScalarAt α} (hb : Expr U b) (hr : ∀ᶠ z in U.line, conj (b z) = b z)

def linear (γ : ℝ) (z : Line α) (t : ℝ) := A.value z t - (γ:ℂ)*t

namespace Inner
variable {A} {j : Fin m} (S : A.Inner b j)

def gain (z : Line α) := (S.scale.ratio z:ℂ)*A.gain z*(S.scale.s z:ℂ)^j.val
def den (z : Line α) := dilate (A.den z) (S.scale.s z)
def num (z : Line α) := (b z/(S.scale.s z:ℂ)^(j.val+1)) • S.den z +
  ((S.scale.s z:ℂ)^(j.val+1))⁻¹ • dilate (A.num z) (S.scale.s z)

theorem expr_den (i) : Expr U (fun z => S.den z i) :=
  (A.hd i).mul (S.scale.expr.expr.pow i.val)

def field : Field U m where
  clock := S.scale.clock
  state := A.state.transform (RealExpr.const U 0) S.scale.expr S.scale.active
  gain := S.gain
  num := S.num
  den := S.den
  hg := (S.scale.expr_ratio.expr.mul A.hg).mul (S.scale.expr.expr.pow j.val)
  hn i := ((hb.div (S.scale.expr.expr.pow _)).mul (S.expr_den i)).add
    ((S.scale.expr.expr.pow _).inv.mul ((A.hn i).mul (S.scale.expr.expr.pow _)))
  hd := S.expr_den
  real := by
    filter_upwards [A.real,hr] with z h hr
    have hd : RealVector (S.den z) := fun i => by simp [den,dilate,h.2.2 i]
    refine ⟨by simp [gain,h.1],fun i => ?_,hd⟩
    simp [num,dilate,hr,h.2.1 i,hd i]
  active := by
    filter_upwards [S.scale.active,S.scale.ratio_ne,A.active] with z hs hr ha
    exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr) ha)
      (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hs))

theorem rescale {V : α → Plane → Plane} (h : equation V A.clock A.state (A.withDrift b) A.valid) :
    let B := S.field hb hr
    equation V B.clock B.state (B.linear S.scale.γ) B.valid := by
  refine equation.transform h _ (RealExpr.const U 0) S.scale.expr S.scale.active ?_
  filter_upwards [S.scale.rate,S.scale.active] with z hd hs t ht
  have he : poly (S.den z) t = poly (A.den z) (↑(S.scale.s z*t)) := by rw [den,poly_dilate,Complex.ofReal_mul]
  change poly (S.den z) t ≠ 0 at ht
  rw [he] at ht
  have hv : S.scale.clock.offset z*(dx (fun _ => 0) z+dx S.scale.s z*t)/S.scale.s z = S.scale.γ*t := by
    rw [show dx (fun _ => 0) z = 0 by simp [dx],zero_add,← mul_assoc,hd]
    field_simp
  simp only [zero_add]
  refine ⟨ht,?_⟩
  change S.gain z*poly (S.num z) t/poly (S.den z) t - (S.scale.γ:ℂ)*t =
    (↑(S.scale.ratio z/S.scale.s z):ℂ)*A.withDrift b z (S.scale.s z*t) -
      ↑(S.scale.clock.offset z*(dx (fun _ => 0) z+dx S.scale.s z*t)/S.scale.s z)
  rw [hv,Complex.ofReal_mul,sub_left_inj,gain,num,eval_add,eval_smul,eval_smul,poly_dilate,
    ← Complex.ofReal_mul,he,Complex.ofReal_div,withDrift,value,pow_succ]
  have hn := Complex.ofReal_ne_zero.mpr hs
  field_simp

theorem small_gain (hj : 0 < j.val) {l : ℂ} (h : Tendsto A.gain U.line (𝓝 l)) :
    Tendsto S.gain U.line (𝓝 0) := by
  obtain ⟨r,hr⟩ := S.scale.ratio_limit
  have hv := ((Complex.continuous_ofReal.continuousAt.tendsto.comp hr).mul h).mul
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp S.small).pow j.val)
  rw [Complex.ofReal_zero,zero_pow hj.ne',mul_zero] at hv
  exact hv

end Inner
end Hilbert16.Interior.Scene.Field


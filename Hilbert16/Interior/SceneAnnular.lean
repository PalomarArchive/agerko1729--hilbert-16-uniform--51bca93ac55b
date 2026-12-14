module

public import Hilbert16.Interior.SceneJointPacket

@[expose] public section

/-! # The doubly weighted annular equation near a dominant pair -/

noncomputable section
open Set Filter
open scoped Topology ComplexConjugate
namespace Hilbert16.Interior.Scene
open Scalar Diagonal Dulac

variable {α ι : Type} [Fintype ι] {U : Generic α} {V : α → Plane → Plane}
  {C : Clock U} {D : Coordinate U} {g : ScalarAt α} {f : ι → ScalarAt α} {k : ℤ} {w : ι → ℤ}

theorem JointPacket.real (B : JointPacket C D g k f w) (hr : ∀ᶠ z in U.line, conj (g z) = g z) :
    conj (B.unit (B.point,0)) = B.unit (B.point,0) := by
  have h := B.analytic_unit.continuousAt.tendsto.comp B.limit
  refine real_limit (F := U.filter) (h.mono_left U.tested_le) ?_
  filter_upwards [show ∀ᶠ x in U.filter, conj (g (project x)) = g (project x) from hr,
    B.positive.filter_mono U.tested_le,B.gain.filter_mono U.tested_le] with x hr ha he
  have hc := congrArg conj he
  simp only [map_mul,map_zpow₀,Complex.conj_ofReal,hr] at hc
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (mul_pos ha (Real.exp_pos _)).ne') (hc.symm.trans he)

namespace Monomial
variable (W : Monomial U V)

abbrev Ix := Bool × Fin (W.m+1)

def weights (j : W.Ix) := exponent (if j.1 then W.i else W.k) j.2
def data (j : W.Ix) (z : Line α) :=
  if j.1 then extra (W.A.num z) W.i j.2 else extra (W.A.den z) W.k j.2

abbrev Label := JointPacket W.A.clock W.A.state W.cost W.power W.data W.weights

theorem label : Nonempty W.Label := by
  refine joint_packet _ _ _ _ _ _ W.expr_cost W.cost_ne ?_ ?_
  · rintro ⟨b,i⟩
    cases b
    · exact expr_extra W.A.hd _ _
    exact expr_extra W.A.hn _ _
  rintro ⟨b,i⟩
  cases b
  · exact W.hd.small W.A.hd i
  exact W.hn.small W.A.hn i

theorem real_cost : ∀ᶠ z in U.line, conj (W.cost z) = W.cost z := by
  filter_upwards [W.A.baseGain_real,W.A.real] with z hg h
  simp [cost,hg,h.2.1 W.i,h.2.2 W.k]

namespace Label
variable {W} (B : W.Label)

abbrev X := Space (B.J → ℂ) (Profiles.count B.J)
def part (b : Bool) (x : B.X) := 1+∑ i, B.shape x (b,i)
def kernel (x : B.X) := (B.unit x*(part B true x/part B false x)).re

@[simp] theorem part_anchor (b : Bool) : part B b (B.point,0) = 1 := by simp [part,B.anchor]

theorem analytic : AnalyticAt ℝ (kernel B) (B.point,0) := by
  have ha (b) : AnalyticAt ℝ (part B b) (B.point,0) :=
    analyticAt_const.add (Finset.analyticAt_fun_sum _ fun i _ => analyticAt_pi_iff.mp B.analytic_shape (b,i))
  exact (Complex.reCLM.analyticAt _).comp (B.analytic_unit.mul ((ha true).div (ha false) (by simp)))

theorem unit_ne : kernel B (B.point,0) ≠ 0 := by
  simp only [kernel,part_anchor,div_one,mul_one]
  exact real_active (JointPacket.real B W.real_cost) B.active

def price (x : Point α) := B.amplitude x.1*Real.exp ((B.weight:ℝ)*B.clock.log x+(W.power:ℝ)*W.A.state.log x)

theorem motion :
    ∀ᶠ x in U.tested, (V x.1 x.2).1 ≠ 0 ∧
      speed W.A.state.log x (V x.1 x.2) =
        price B x * kernel B (B.A.current B.clock.log W.A.state.log x) * speed B.clock.log x (V x.1 x.2) := by
  filter_upwards [W.A.log_equation B.clock W.motion (W.hd.valid W.A.hd),W.relative_value,
    B.coeff,B.gain] with x h hv he hg
  let z := project x
  let u := W.A.state.sample x
  let w := B.A.current B.clock.log W.A.state.log x
  have hn : correction (W.A.num z) W.i u = part B true w :=
    congrArg (1+·) (Finset.sum_congr rfl (fun i _ => he (true,i)))
  have hd : correction (W.A.den z) W.k u = part B false w :=
    congrArg (1+·) (Finset.sum_congr rfl (fun i _ => he (false,i)))
  refine ⟨h.1,?_⟩
  rw [h.2,hv,hn,hd,← mul_assoc,← mul_assoc,hg,mul_assoc]
  change (↑(price B x)*(B.unit w*(part B true w/part B false w)):ℂ).re * _ = _
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rfl

end Label
end Monomial
end Hilbert16.Interior.Scene


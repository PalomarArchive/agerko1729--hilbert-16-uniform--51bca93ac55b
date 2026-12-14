module

public import Hilbert16.Interior.SceneJoint
public import Hilbert16.Interior.SceneLogState

@[expose] public section

/-! # Exact power conversion in signed logarithmic coordinates -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Base Diagonal

variable {α ι : Type} [Fintype ι] {U : Generic α} {C : Clock U}
  {f : ι → ScalarAt α} (D : Coordinate U)

def Array2.build (C : Clock U) (e : Bool) (t : ι → Term α) (w : ι → ℤ) : Array2 α ι :=
  ⟨fun a i => (t i).coefficient a (C.center a) * ↑((sign e)^(w i)),
    fun i => (t i).weight,fun i => w i⟩

omit [Fintype ι] in
theorem Array2.eval_build (C : Clock U) (e : Bool) (t : ι → Term α) (w : ι → ℤ)
    (he : ∀ᶠ x in U.tested, 0 < sign e * D.sample x) :
    ∀ᶠ x in U.tested, ∀ i, (Array2.build C e t w).eval x.1 (C.log x) (D.log x) i =
      C.value (t i) (project x)*(D.sample x:ℂ)^w i := by
  filter_upwards [he,U.from_base.eventually C.positive] with x h ht i
  change 0 < C.τ (project x) at ht
  rw [← Complex.ofReal_zpow,power_log h]
  simp only [Array2.eval,Array2.build,Rat.cast_intCast,Real.exp_add,Clock.value,Term.eval,
    Real.rpow_def_of_pos ht,Clock.log,Coordinate.log,Complex.ofReal_mul,mul_comm (Real.log _)]
  change _ = (t i).coefficient x.1 (C.center x.1) * _ * _
  ring

namespace Scheme
variable (S : Scheme C f) (i : ι) (w : ℤ)

theorem joint_limit (h : Tendsto (fun x => f i (project x)*(D.sample x:ℂ)^w) U.tested (𝓝 0)) :
    Tendsto (fun x => C.value (S.output i) (project x)*(D.sample x:ℂ)^w) U.tested (𝓝 0) := by
  have hu := (analyticAt_pi_iff.mp S.analytic i).continuousAt.tendsto.comp S.lim
  have he := h.div hu (S.margin i)
  rw [zero_div] at he
  refine he.congr' ?_
  filter_upwards [U.from_base.eventually S.formula,hu.eventually_ne (S.margin i)] with x hx hn
  simp only [Function.comp_apply] at hn ⊢
  refine (div_eq_iff hn).mpr ?_
  simp only [hx i]
  exact mul_right_comm _ _ _

theorem joint_gain {e : Bool} (he : ∀ᶠ x in U.tested, 0 < sign e * D.sample x)
    (hn : ∀ᶠ x in U.base, f i x ≠ 0) :
    ∀ᶠ x in U.tested, (C.offset (project x):ℂ)*f i (project x)*(D.sample x:ℂ)^w =
      (↑(S.amount i x.1*Real.exp ((((S.output i).weight:ℝ)+1)*C.log x+(w:ℝ)*D.log x)):ℂ) *
        ((↑((sign e)^w):ℂ)*sign C.direction*S.phase i x.1*S.shape (S.args (project x)) i) := by
  filter_upwards [S.gain_formula i hn,he] with x hg he
  rw [hg,← Complex.ofReal_zpow,power_log he,Real.exp_add]
  simp only [Complex.ofReal_mul,Coordinate.log]
  ring

end Scheme
end Hilbert16.Interior.Scene

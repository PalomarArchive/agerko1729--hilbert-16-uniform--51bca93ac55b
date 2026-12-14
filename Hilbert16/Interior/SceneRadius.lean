module

public import Hilbert16.Interior.SceneLimit

@[expose] public section

/-! # A compatible monomial baseline for a positive algebraic scale -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Base

variable {α : Type} {U : Generic α} (C : Clock U)

def Clock.radius (t : Term α) : Radius α :=
  ⟨fun p => ‖t.coefficient p (C.center p)‖,t.weight,fun _ => norm_nonneg _⟩

theorem Clock.radius_eq (t : Term α) :
    ∀ᶠ z in U.base, C.scale (C.radius t) z = ‖C.value t z‖ := by
  filter_upwards [C.positive] with z h
  have ht : 0 < C.τ z := h
  simp [scale,radius,Radius.eval,value,Term.eval,abs_of_pos (Real.rpow_pos_of_pos ht _)]

structure Scale where
  clock : Clock U
  nearer : clock.nearer C.center
  radius : Radius α
  positive : ∀ᶠ z in U.base, 0 < clock.scale radius z

namespace Scale
variable {C} (S : Scale C)

def s := S.clock.scale S.radius
def γ : ℝ := S.radius.weight
def ratio (z : Line α) := S.clock.offset z/C.offset z

theorem expr : RealExpr U S.s := S.clock.scaled S.radius
theorem expr_ratio : RealExpr U S.ratio := S.clock.expr_offset.div C.expr_offset
theorem active : ∀ᶠ z in U.base, S.s z ≠ 0 := S.positive.mono fun _ h => h.ne'
theorem rate : ∀ᶠ z in U.base, S.clock.offset z*dx S.s z = S.γ*S.s z := S.clock.rate S.radius

theorem ratio_ne : ∀ᶠ z in U.base, S.ratio z ≠ 0 :=
  (S.clock.valid.and C.valid).mono fun _ h => div_ne_zero h.1 h.2

theorem ratio_limit : ∃ l, Tendsto S.ratio U.line (𝓝 l) := by
  refine bounded_limit (B := 1) ?_
  filter_upwards [S.nearer.filter_mono U.line_le,C.valid.filter_mono U.line_le] with z h hn
  rw [ratio,Real.norm_eq_abs,abs_div,div_le_one (abs_pos.mpr hn)]
  exact h

theorem prepare (C : Clock U) {q : RealAt α} (hq : RealExpr U q)
    (ha : ∀ᶠ z in U.line, 0 < q z) :
    ∃ (S : Scale C) (v : ℝ), 0 < v ∧ Tendsto (fun z => q z/S.s z) U.line (𝓝 v) := by
  obtain ⟨T,ht,⟨D⟩⟩ := Scheme.raw (fun _ : Unit => hq.expr.control) C.center
  let r := T.radius (D.output ())
  have he : ∀ᶠ z in U.line, q z = T.scale r z * ‖D.shape (D.args z) ()‖ := by
    filter_upwards [ha,D.formula.filter_mono U.line_le,(T.radius_eq (D.output ())).filter_mono U.line_le]
      with z h hf hr
    have hq' := congrArg norm (hf ())
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h,← hr] at hq'
    exact hq'
  have hn : ∀ᶠ z in U.line, T.scale r z ≠ 0 := (ha.and he).mono fun _ h =>
    left_ne_zero_of_mul (h.2 ▸ h.1.ne')
  have hp : ∀ᶠ z in U.base, 0 < T.scale r z := by
    filter_upwards [(T.scaled r).lift_ne hn,T.radius_eq (D.output ())] with z hn' hr
    exact lt_of_le_of_ne (hr.symm ▸ norm_nonneg _) hn'.symm
  refine ⟨⟨T,ht,r,hp⟩,_,norm_pos_iff.mpr (D.margin ()),(D.unit_limit ()).norm.congr' ?_⟩
  exact (he.and hn).mono fun _ h => (eq_div_iff h.2).mpr ((mul_comm ..).trans h.1.symm)

theorem small {q : RealAt α} {v : ℝ} (hq : Tendsto q U.line (𝓝 0)) (hv : 0 < v)
    (hr : Tendsto (fun z => q z/S.s z) U.line (𝓝 v)) : Tendsto S.s U.line (𝓝 0) := by
  have h := hq.div hr hv.ne'
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [hr.eventually_ne hv.ne'] with z he
  have hq' : q z ≠ 0 := fun hh => he (by rw [hh,zero_div])
  exact div_div_cancel₀ hq'

end Scale
end Hilbert16.Interior.Scene

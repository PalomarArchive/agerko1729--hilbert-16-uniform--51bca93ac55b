module

public import Hilbert16.Interior.ClockAnchor

@[expose] public section

/-! # Rewriting time monomials near an active baseline -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Base

variable {α ι : Type} {U : Generic α} (C : Clock U)

structure Bin where
  base : α → ℝ
  positive : ∀ᶠ z in U.base, 0 < base z.1
  approx : Tendsto (fun z => C.τ z/base z.1) U.line (𝓝 1)
  clock : Clock U
  equation : clock.center = C.atBaseline base
  nearer : clock.nearer C.center

theorem Clock.bin {T : Term α} (hw : T.weight ≠ 0) {l : ℂ} (hl : l ≠ 0)
    (h : Tendsto (C.value T) U.line (𝓝 l)) : Nonempty (Bin C) := by
  obtain ⟨a,ha,he⟩ := C.baseline hw hl h
  obtain ⟨D,hD,hn⟩ := C.anchor ha he
  exact ⟨⟨a,ha,he,D,hD,hn⟩⟩

namespace Bin
variable {C} (b : Bin C)

def variableAt : Term α :=
  ⟨fun p _ => ↑(sign C.direction * sign b.clock.direction / b.base p),1⟩

def freeze (T : Term α) : Term α :=
  ⟨fun p _ => T.eval p (C.center p) (b.base p),0⟩

theorem variable_eq : ∀ᶠ z in U.base, b.clock.value b.variableAt z = ↑(C.τ z/b.base z.1-1) := by
  filter_upwards [b.positive] with z h
  have he : sign C.direction*sign b.clock.direction/b.base z.1 * b.clock.τ z = C.τ z/b.base z.1-1 := by
    simp only [Clock.τ,side_mul,b.equation,Clock.atBaseline]
    field_simp
    cases C.direction <;> cases b.clock.direction <;> simp [sign] <;> ring
  simp only [Clock.value,variableAt,Term.eval,Rat.cast_one,Real.rpow_one,← Complex.ofReal_mul,he]

theorem variable_limit : Tendsto (b.clock.value b.variableAt) U.line (𝓝 0) := by
  have h := Complex.continuous_ofReal.continuousAt.tendsto.comp (b.approx.sub_const 1)
  simp only [sub_self,Complex.ofReal_zero] at h
  exact h.congr' ((b.variable_eq.filter_mono U.line_le).mono fun _ h => h.symm)

def factor (q : ℚ) (z : ℂ) := (↑((1+z.re)^(q:ℝ)):ℂ)

@[simp] theorem factor_zero (q : ℚ) : factor q 0 = 1 := by simp [factor]

theorem analytic_factor (q : ℚ) : AnalyticAt ℝ (factor q) 0 := by
  have h : AnalyticAt ℝ (fun z : ℂ => 1+z.re) 0 := analyticAt_const.add (Complex.reCLM.analyticAt _)
  exact (Complex.ofRealCLM.analyticAt _).comp ((Euler.analytic_power _ zero_lt_one).comp_of_eq h (by simp))

theorem recover (T : Term α) :
    ∀ᶠ z in U.base, C.value T z = b.clock.value (b.freeze T) z * factor T.weight (b.clock.value b.variableAt z) := by
  filter_upwards [b.positive,b.variable_eq,C.positive] with z hb he ht
  have h : 0 < C.τ z := ht
  rw [he]
  simp only [Clock.value,freeze,Term.eval,Rat.cast_zero,Real.rpow_zero,Complex.ofReal_one,mul_one,factor,
    Complex.ofReal_re,add_sub_cancel,mul_assoc,← Complex.ofReal_mul,← Real.mul_rpow hb.le (div_nonneg h.le hb.le),
    mul_div_cancel₀ _ hb.ne']

theorem freeze_limit {T : Term α} {l : ℂ} (h : Tendsto (C.value T) U.line (𝓝 l)) :
    Tendsto (b.clock.value (b.freeze T)) U.line (𝓝 l) := by
  have he := (analytic_factor T.weight).continuousAt.tendsto.comp b.variable_limit
  rw [factor_zero] at he
  have hd := h.div he one_ne_zero
  rw [div_one] at hd
  refine hd.congr' ?_
  filter_upwards [(b.recover T).filter_mono U.line_le,he.eventually_ne one_ne_zero] with z hh hn
  exact (div_eq_iff hn).mpr hh

end Bin
end Hilbert16.Interior.Scene


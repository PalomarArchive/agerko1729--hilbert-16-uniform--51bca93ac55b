module

public import Hilbert16.Interior.SceneSpeed
public import Hilbert16.Interior.SceneCover

@[expose] public section

/-! # A signed logarithmic state and its transverse differential -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Dulac

variable {α : Type} {U : Generic α} (D : Coordinate U)

theorem sign_ne (e : Bool) : sign e ≠ 0 := by cases e <;> norm_num [sign]

theorem power_log {e : Bool} {v : ℝ} (hv : 0 < sign e*v) (n : ℤ) :
    v^n = (sign e)^n*Real.exp ((n:ℝ)*Real.log v) := by
  have hl : Real.log (sign e*v) = Real.log v := by cases e <;> simp [sign]
  rw [← hl,mul_comm (n:ℝ),← Real.rpow_def_of_pos hv,Real.rpow_intCast,← mul_zpow,← mul_assoc,sign_inv,one_mul]

namespace Coordinate

def log (x : Point α) := Real.log (D.sample x)

theorem represent_log : Realized U D.log := by
  obtain ⟨e,he⟩ := D.track.sign D.nonzero
  have h := D.represent.map (v := fun u : ℝ => sign e*u) ((Bridge.Code.const _).mul .var) (fun _ => analyticAt_const.mul analyticAt_id)
  refine (h.log he).congr (.of_forall fun _ => ?_)
  cases e <;> simp [log,sign]

theorem log_deriv : ∀ᶠ x in U.tested, Smooth D.log x ∧
    ∀ v, Scene.speed D.log x v = Scene.speed D.sample x v / D.sample x := by
  filter_upwards [D.differential,D.nz] with x h hn
  have ht : Smooth D.sample x := h.1
  refine ⟨h.1.log hn,fun v => ?_⟩
  exact (ht.change (f := fun _ => Real.log) (Real.hasDerivAt_log hn)).trans (div_eq_inv_mul ..).symm

theorem log_cross (C : Clock U) : ∀ᶠ x in U.tested, transverse C.log D.log x := by
  filter_upwards [Coordinate.cross C D,D.log_deriv,D.nz] with x h ht hn
  obtain ⟨v,hv,hz⟩ := h
  exact ⟨v,hv,by rw [ht.2]; exact div_ne_zero hz hn⟩

end Coordinate

variable {m : ℕ} (A : Field U m) {V : α → Plane → Plane}

theorem Field.log_equation (C : Clock U) (h : A.trueFor V)
    (hv : ∀ᶠ x in U.tested, A.valid (project x) (A.state.sample x)) :
    ∀ᶠ x in U.tested, (V x.1 x.2).1 ≠ 0 ∧
      speed A.state.log x (V x.1 x.2) =
        ((C.offset (project x):ℂ) * (A.value (project x) (A.state.sample x) /
          (A.state.sample x*A.clock.offset (project x):ℝ))).re * speed C.log x (V x.1 x.2) := by
  filter_upwards [equation.log h hv,A.state.log_deriv,A.clock.log_deriv,C.log_deriv,U.from_base.eventually C.valid]
    with x h hs ht hd hn
  refine ⟨h.1,?_⟩
  rw [hs.2,h.2,ht.2,hd.2]
  simp only [div_eq_mul_inv,← Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,
    mul_zero,zero_mul,sub_zero,mul_inv_rev]
  field_simp

end Hilbert16.Interior.Scene

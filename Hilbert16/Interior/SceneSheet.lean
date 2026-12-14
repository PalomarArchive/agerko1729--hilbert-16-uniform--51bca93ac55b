module

public import Hilbert16.Interior.SceneAnnular
public import Hilbert16.Interior.SceneLogTrack

@[expose] public section

/-! # Logarithmic dynamics on a prepared annulus -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Diagonal Dulac

variable {d : ℕ} (U : Generic (RegularField d))

abbrev Reading (d : ℕ) := Point (RegularField d) → ℝ

structure Sheet where
  t : Reading d
  v : Reading d
  dir : Bool
  frame : LocalFrame U t v dir
  smooth : ∀ᶠ x in U.tested, Smooth t x ∧ Smooth v x
  Q : FiniteSpace
  n : ℕ
  point : Q.X
  a : RegularField d → Space Q.X n
  r : Fin n → ℚ
  β : Fin n → ℚ
  powers : ∀ i, r i ≠ 0 ∨ β i ≠ 0
  limit : Tendsto (fun x => joint r β (a x.1) (t x) (v x)) U.tested (𝓝 (point,0))
  f : Space Q.X n → ℝ
  analytic : AnalyticAt ℝ f (point,0)
  active : f (point,0) ≠ 0
  B : RegularField d → ℝ
  positive : ∀ᶠ x in U.tested, 0 < B x.1
  l : ℚ
  k : ℚ
  tracked : Track U (fun x => B x.1*Real.exp ((l:ℝ)*t x+(k:ℝ)*v x))
  motion : ∀ᶠ x in U.tested, speed v x (x.1.V x.2) =
    B x.1*Real.exp ((l:ℝ)*t x+(k:ℝ)*v x)*f (joint r β (a x.1) (t x) (v x))*speed t x (x.1.V x.2)

variable {U} {W : Monomial U RegularField.V}

namespace Monomial.Label
variable (B : W.Label)

def sheet : Sheet U := by
  have hv := (motion B).mono fun _ h => h.1
  let b := (B.clock.orientation hv).choose
  have hb := (B.clock.orientation hv).choose_spec
  let k : ℚ := W.power
  have ht := (Track.parameter U B.amplitude).mul
    ((B.clock.track_exp B.weight).mul (W.A.state.track_exp k))
  refine ⟨B.clock.log,W.A.state.log,b,
    ⟨B.clock.represent_log,W.A.state.represent_log,hv,hb,W.A.state.log_cross B.clock⟩,
    (B.clock.log_deriv.and W.A.state.log_deriv).mono (fun _ h => ⟨h.1.1,h.2.1⟩),
    pack (B.J → ℂ),_,B.point,B.A.pick,B.A.r,B.A.β,B.A.nontrivial,B.limit,
    kernel B,analytic B,unit_ne B,B.amplitude,B.positive,B.weight,k,?_,?_⟩
  · exact ht.congr (.of_forall fun _ => by simp only [Pi.mul_apply,Real.exp_add])
  filter_upwards [motion B] with x hx
  simp only [k,Rat.cast_intCast]
  exact hx.2

end Monomial.Label

namespace Sheet
variable (A : Sheet U)

def price (x : Point (RegularField d)) := A.B x.1*Real.exp ((A.l:ℝ)*A.t x+(A.k:ℝ)*A.v x)
def current (x : Point (RegularField d)) := joint A.r A.β (A.a x.1) (A.t x) (A.v x)
def ratio (x : Point (RegularField d)) := A.price x*A.f (A.current x)

theorem price_pos : ∀ᶠ x in U.tested, 0 < A.price x :=
  A.positive.mono fun _ h => mul_pos h (Real.exp_pos _)

theorem unit_limit : Tendsto (A.f ∘ A.current) U.tested (𝓝 (A.f (A.point,0))) :=
  A.analytic.continuousAt.tendsto.comp A.limit

theorem sign : ∃ e : Bool, ∀ᶠ x in U.tested, 0 < Scene.sign e*A.ratio x := by
  rcases lt_or_gt_of_ne A.active with h|h
  · refine ⟨false,?_⟩
    filter_upwards [A.price_pos,A.unit_limit.eventually_lt_const h] with x hp hv
    simpa [Scene.sign,ratio] using mul_neg_of_pos_of_neg hp hv
  refine ⟨true,?_⟩
  filter_upwards [A.price_pos,A.unit_limit.eventually_const_lt h] with x hp hv
  simpa [Scene.sign,ratio] using mul_pos hp hv

theorem slope (b : Bool) : ∀ᶠ x in U.tested, speed A.v x (oriented b x.1.V x.2) =
    A.ratio x*speed A.t x (oriented b x.1.V x.2) := A.motion.mono fun _ h => orient_speed h b

end Sheet
end Hilbert16.Interior.Scene


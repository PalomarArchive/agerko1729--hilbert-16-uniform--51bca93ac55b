module

public import Hilbert16.Interior.SceneAction

@[expose] public section

/-! # Changing from a logarithmic coordinate to an oriented action -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene.Action.Data
open Dulac Diagonal

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] {n d : ℕ}
    {r : Fin n → ℚ} {l : ℚ} {b : Space Q n → ℝ} {p : Q} {D : Correction r l b p}
    {U : Generic (RegularField d)} {a : RegularField d → Space Q n} {B : RegularField d → ℝ}
    {t z : Reading d} {e : Bool} (A : Data D U a B t)

def rate (_A : Data D U a B t) (x : Point (RegularField d)) := D.rate (Damping.arg r a t x)

theorem realized (ht : Realized U t) : Realized U A.w := by
  have ha := (Damping.represent_arg (a := a) ht).compact A.point D.analytic_g
  have hh := (Realized.parameter U A.k).pair (ht.pair ha)
  exact hh.map (v := fun w : ℝ × Plane => w.1*Real.exp ((l:ℝ)*(w.2.1+w.2.2)))
    (Bridge.Code.first.mul ((Bridge.Code.const _).mul (Bridge.Code.second.fst.add Bridge.Code.second.snd)).exp)
    fun _ => analyticAt_fst.mul (analyticAt_const.mul
      ((analyticAt_fst.comp analyticAt_snd).add (analyticAt_snd.comp analyticAt_snd))).rexp'

omit [FiniteDimensional ℝ Q] in
theorem jacobian (hs : ∀ᶠ x in U.tested, Smooth t x) :
    ∀ᶠ x in U.tested, Smooth A.w x ∧ 0 < A.rate x ∧
      ∀ v, speed A.w x v = (l:ℝ)*A.w x*A.rate x*speed t x v := by
  filter_upwards [hs,A.point.eventually D.near] with x ht h
  have hd := D.action_deriv (a x.1) h (A.k x.1)
  exact ⟨hd.differentiableAt.comp x.2 (f := fun y => t (x.1,y)) ht,h.positive,
    fun _ => ht.change (f := fun u => D.action (a u) (A.k u)) hd⟩

theorem frame (H : LocalFrame U t z e) (hs : ∀ᶠ x in U.tested, Smooth t x) :
    ∃ b, LocalFrame U A.w z b := by
  obtain ⟨i,hi⟩ := sign_positive (show (l:ℝ) ≠ 0 by exact_mod_cast A.active)
  refine ⟨Damping.flip i e,A.realized H.clock,H.state,H.vertical,?_,?_⟩
  · filter_upwards [A.jacobian hs,H.inc,A.pos] with x hd ht hp
    rw [hd.2.2,Damping.flipped]
    convert mul_pos (mul_pos (mul_pos hi hp) hd.2.1) ht using 1; ring
  filter_upwards [H.cross,A.jacobian hs] with x hc hd
  obtain ⟨v,hv,hh⟩ := hc
  exact ⟨v,by rw [hd.2.2,hv,mul_zero],hh⟩

omit [FiniteDimensional ℝ Q] in
theorem speed_eq (hs : ∀ᶠ x in U.tested, Smooth t x) :
    ∀ᶠ x in U.tested, ∀ v, sign A.e*(1+A.ratio x)*speed A.w x v =
      gain l B t x*b (Damping.arg r a t x)*speed t x v := by
  filter_upwards [A.jacobian hs,A.unit,A.point.eventually D.near,A.pos] with x hd he hh hp v
  rw [hd.2.2,hh.factor,← mul_assoc (gain _ _ _ _),he]
  unfold ratio rate
  field_simp

end Hilbert16.Interior.Scene.Action.Data

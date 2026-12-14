module

public import Hilbert16.Interior.SceneSplit

@[expose] public section

/-! # Corrected pure-profile coordinate, Jacobian and residual quotient -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene.Split
open Dulac Diagonal Hilbert16.Interior.Scene.Affine

variable {d : ℕ} {U : Generic (RegularField d)} (A : Sheet U)
  {l : ℚ} {b : S A → ℝ} (D : Correction (u A) l b A.point)

theorem pure_limit : Tendsto (fun x => monomials (u A) (target A x.1).1 (A.v x)) U.tested (𝓝 (A.point,0)) :=
  (limit A).fst_nhds.congr' (.of_forall fun x => (pure A x).symm)

theorem represent : Realized U (time A D) :=
  (A.frame.state.pair ((Damping.represent_arg (a := fun x => (target A x).1) A.frame.state).compact
    (pure_limit A) D.analytic_g)).map
      (v := fun w : ℝ × ℝ => w.1+w.2) (Bridge.Code.first.add .second) fun _ => analyticAt_fst.add analyticAt_snd

theorem jacobian : ∀ᶠ x in U.tested, Smooth (time A D) x ∧
    0 < D.rate (current A x).1 ∧ ∀ v, speed (time A D) x v = D.rate (current A x).1*speed A.v x v := by
  filter_upwards [A.smooth,(pure_limit A).eventually D.near] with x hs hh
  have hm := D.time_deriv hh
  rw [← pure]
  exact ⟨hm.differentiableAt.comp x.2 (f := fun y => A.v (x.1,y)) hs.2,hh.positive,
    fun _ => hs.2.change (f := fun z => D.time (target A z).1) hm⟩

theorem frame : LocalFrame U A.t (time A D) A.dir := by
  refine ⟨A.frame.clock,represent A D,A.frame.vertical,A.frame.inc,?_⟩
  filter_upwards [A.frame.cross,jacobian A D] with x h he
  obtain ⟨v,hv,hw⟩ := h
  exact ⟨v,hv,by rw [he.2.2]; exact mul_ne_zero he.2.1.ne' hw⟩

def factor (w : Y A) := A.f (join A (recover A D w))/A.f (recover A D w).1

theorem analytic_factor : AnalyticAt ℝ (factor A D) ((A.point,0),0) := by
  have h := analytic_recover A D
  refine (A.analytic.comp_of_eq ((analytic_join A _).comp h) ?_).div
    (A.analytic.comp_of_eq (analyticAt_fst.comp h) ?_) ?_
  · simp only [Function.comp_apply,anchor,joined_zero]
  · simp only [anchor]
  simpa only [Function.comp_apply,anchor] using A.active

theorem factor_full (x : Point (RegularField d)) (h : D.At (current A x).1) :
    factor A D (shift A D (current A x)) = A.f (A.current x)/A.f (current A x).1 := by
  rw [factor,undo _ _ _ h,current,joined]

theorem factor_reset (x : Point (RegularField d)) (h : D.At (current A x).1) (hn : A.f (current A x).1 ≠ 0) :
    factor A D (reset (shift A D (current A x))) = 1 := by
  rw [factor,reset_recover,undo _ _ _ h,reset,joined_zero,div_self hn]

end Hilbert16.Interior.Scene.Split

module

public import Hilbert16.Connectors.Short
public import Hilbert16.Rank.Division

@[expose] public section

/-!
# Analytic residual and transverse derivative for rule L

The output ordinate does not enter the normalization. The entire
transfer residual therefore has derivative minus one in that
direction, including off the matching locus.
-/

namespace Hilbert16.Connector

open Dulac Set Filter Function
open scoped Topology

noncomputable section

variable {d : ℕ} (A : Transfer d)

theorem analytic_size {x : Plane × Plane} (h : x.1.1 < x.2.1) :
    AnalyticAt ℝ (fun y : Plane × Plane => size y.1 y.2) x :=
  (Real.contDiffAt_sqrt (sub_pos.mpr h).ne').analyticAt.comp_of_eq
    ((analyticAt_fst.comp analyticAt_snd).sub (analyticAt_fst.comp analyticAt_fst)) rfl

theorem analytic_data {x : Data d × Plane × Plane} (ha : 0 < val x.1.1 x.2.1)
    (hb : x.2.1.1 < x.2.2.1) :
    AnalyticAt ℝ (fun y : Data d × Plane × Plane => normalize y.1 y.2.1 (size y.2.1 y.2.2)) x := by
  let c := fun y : Data d × Plane × Plane => (y.1,y.2.1,size y.2.1 y.2.2)
  have hc : AnalyticAt ℝ c x := analyticAt_fst.prod
    ((analyticAt_fst.comp analyticAt_snd).prod ((analytic_size (x := x.2) hb).comp analyticAt_snd))
  exact (analytic_normalize (c x) ha.ne').comp hc

theorem analytic_residual {x : Data d × Plane × Plane} (h : admissible A x.1 x.2.1 x.2.2) :
    AnalyticAt ℝ (fun y : Data d × Plane × Plane => residual A y.1 y.2.1 y.2.2) x := by
  have hr := (analytic_size h.2.1).comp (analyticAt_snd (p := x) (𝕜 := ℝ))
  have hc := analytic_data h.1 h.2.1
  have hz := A.analytic _ (valid_input A _ h) 1 (right_mem_Icc.mpr zero_le_one)
  have ht : AnalyticAt ℝ (fun y : Data d × Plane × Plane =>
      A.z ((normalize y.1 y.2.1 (size y.2.1 y.2.2),0),1)) x :=
    hz.comp_of_eq ((hc.prod analyticAt_const).prod analyticAt_const) rfl
  exact (((analyticAt_snd.comp (analyticAt_fst.comp analyticAt_snd)).add (hr.mul ht)).sub
    (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd)))

theorem residual_derivative (p : Data d) {q e : Plane} (h : admissible A p q e) :
    fderiv ℝ (fun y : Plane × Plane => residual A p y.1 y.2) (q,e) (0,(0,1)) = -1 := by
  let f := fun y : Plane × Plane => residual A p y.1 y.2
  have ha : AnalyticAt ℝ f (q,e) := (analytic_residual A (x := (p,q,e)) h).comp_of_eq
    (analyticAt_const.prod analyticAt_id) rfl
  let c := fun t : ℝ => (q,(e.1,t))
  have hc : HasDerivAt c (0,(0,1)) e.2 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))
  have hd := ha.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq e.2 hc rfl
  exact hd.unique ((hasDerivAt_id' e.2).const_sub (prediction A p q (size q e) 1))

theorem residual_regular (p : Data d) {q e : Plane} (h : admissible A p q e) :
    fderiv ℝ (fun y : Plane × Plane => residual A p y.1 y.2) (q,e) ≠ 0 := by
  intro he
  have hh := residual_derivative A p h
  rw [he] at hh
  simp at hh

theorem near_admissible {x : Data d × Plane × Plane} (h : admissible A x.1 x.2.1 x.2.2) :
    ∀ᶠ y in 𝓝 x, admissible A y.1 y.2.1 y.2.2 := by
  have ha : AnalyticAt ℝ (fun y : Data d × Plane × Plane => val y.1.1 y.2.1) x :=
    (analytic_val _).comp ((analyticAt_fst.comp analyticAt_fst).prod (analyticAt_fst.comp analyticAt_snd))
  exact (continuousAt_const.eventually_lt ha.continuousAt h.1).and
    ((continuousAt_snd.fst.fst.eventually_lt continuousAt_snd.snd.fst h.2.1).and
      ((analytic_data h.1 h.2.1).continuousAt.norm.eventually_lt continuousAt_const h.2.2))

end
end Hilbert16.Connector

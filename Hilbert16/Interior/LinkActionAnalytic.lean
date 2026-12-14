module

public import Hilbert16.Interior.LinkActionRate

@[expose] public section

/-! # Analyticity along trajectories in corrected action time -/

noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Action
open Dulac
variable {Q X : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m n : ℕ} {f : KernelArg Q n → ℝ} {x : X} {v : X → Q} {w : X → Amplitudes n} {j : X → ℝ}

theorem difference (hv : AnalyticAt ℝ v x) (hw : AnalyticAt ℝ w x) (hz : AnalyticAt ℝ j x)
    (ha : AnalyticAt ℝ f (v x,w x,j x)) (hb : AnalyticAt ℝ f (v x,0,j x)) :
    AnalyticAt ℝ (fun t => f (v t,w t,j t)-f (v t,0,j t)) x :=
  (ha.comp_of_eq (hv.prod (hw.prod hz)) rfl).sub (hb.comp_of_eq (hv.prod (analyticAt_const.prod hz)) rfl)

variable (E : Profile n) (up : Bool) (S : Profile m) (β : Amplitudes n)
  {F : KernelArg (Q × Amplitudes m) n → ℝ} {q : Q} {a : Amplitudes n} {b : Amplitudes m}
  {y : Plane} {L t z : ℝ}

theorem analytic_root (hy : Region y) (ht : t ∈ Time) (ha : AnalyticAt ℝ f (q,values E up (weights E up) a y t,z))
    (hb : AnalyticAt ℝ f (q,0,z)) : AnalyticAt ℝ (root E up f) (((q,a,y),L),t,z) := by
  let x : Input Q n × Plane := (((q,a,y),L),t,z)
  have hv : AnalyticAt ℝ (fun w : Input Q n × Plane => w.1.1) x := analyticAt_fst.comp analyticAt_fst
  have hs : AnalyticAt ℝ (fun w : Input Q n × Plane => w.2.1) x := analyticAt_fst.comp analyticAt_snd
  have hu := analyticAt_snd.comp (analyticAt_snd.comp hv)
  have hw := analytic_values E up (weights E up) hu hy (analyticAt_fst.comp (analyticAt_snd.comp hv)) hs ht
  exact ((analyticAt_snd.comp analyticAt_fst).neg.mul (analyticAt_snd.comp analyticAt_snd)).add
    ((analyticG up hu hy hs ht).mul (difference (analyticAt_fst.comp hv) hw (analyticAt_snd.comp analyticAt_snd) ha hb))

theorem analytic_layers (hy : Region y) (ht : t ∈ Time)
    (ha : AnalyticAt ℝ F ((q,values S true (weights S true) b y t),values E true β ((four E).val a L t) y t,z))
    (hb : AnalyticAt ℝ F ((q,values S true (weights S true) b y t),0,z)) :
    AnalyticAt ℝ (layers S E β F) ((((q,b),a,y),L),t,z) := by
  let P := Input (Q × Amplitudes m) n × Plane
  let x : P := ((((q,b),a,y),L),t,z)
  have hv : AnalyticAt ℝ (fun w : P => w.1.1) x := analyticAt_fst.comp analyticAt_fst
  have hl : AnalyticAt ℝ (fun w : P => w.1.2) x := analyticAt_snd.comp analyticAt_fst
  have hs : AnalyticAt ℝ (fun w : P => w.2.1) x := analyticAt_fst.comp analyticAt_snd
  have hu := analyticAt_snd.comp (analyticAt_snd.comp hv)
  have hj := analyticAt_fst.comp hv
  have hq := (analyticAt_fst.comp hj).prod (analytic_values S true (weights S true) hu hy (analyticAt_snd.comp hj) hs ht)
  have hw := analytic_values E true β hu hy ((four E).analytic_val (analyticAt_fst.comp (analyticAt_snd.comp hv)) hl hs) hs ht
  exact (hl.mul (analyticH hu hy hs ht)).mul (difference hq hw (analyticAt_snd.comp analyticAt_snd) ha hb)

end Hilbert16.Interior.Links.Action


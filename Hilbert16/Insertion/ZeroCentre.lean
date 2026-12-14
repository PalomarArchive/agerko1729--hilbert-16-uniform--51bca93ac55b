module

public import Hilbert16.Insertion.Square

@[expose] public section

/-! Agreement of two root graphs as full germs at late inputs. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.Square
open Elimination
variable {B : Box} {A : B.Axis} {F : B.Scalar} (S : A.Simple F) (C : A.Contacts (F*F) 2)

theorem agree (ha : ∀ᶠ z in B.ranges, AnalyticAt ℝ F z) :
    StateGraph.embed C =ᶠ[A.rest.nearby] ZeroGraph.embed S := by
  let z := fun p : B.X × A.E => S.box.root (p,0)
  have ht : Tendsto z A.rest.ranges (𝓝 A.t) := S.limit.comp (tendsto_id.prodMk tendsto_const_nhds)
  have hk : ∀ᶠ p in A.rest.ranges, (p,0) ∈ C.chart.U := (tendsto_id.prodMk tendsto_const_nhds) C.chart.large
  refine eventually_bind.mpr ?_
  filter_upwards [hk,ZeroGraph.large S,(ZeroGraph.goes S).eventually ha,
    ht.eventually (Metric.ball_mem_nhds _ C.chart.pos)] with p hp hs ha hz
  let I := fun p : B.X × A.E => (p,(0:ℝ))
  have hI : ContinuousAt I p := continuousAt_id.prodMk continuousAt_const
  have hu : ContinuousAt z p := (S.box.analytic_root _ hs).continuousAt.comp (f := I) hI
  change AnalyticAt ℝ F (A.put (p,z p)) at ha
  have hF : AnalyticAt ℝ (A.field F) (p,z p) := ha.comp (A.analytic _)
  filter_upwards [hI.eventually (C.chart.box.openSet.eventually_mem hp),
    hI.eventually (S.box.openSet.eventually_mem hs),hu.eventually (Metric.isOpen_ball.eventually_mem hz),
    (continuousAt_id.prodMk hu).eventually hF.eventually_analyticAt] with q hq hw hb hf
  have hh : A.field F (q,z q) = 0 := S.apply_restore hw
  have hd : vertical (A.field (F*F)) (2-1) (q,z q) = 0 := by
    change vertical (A.field F * A.field F) 1 (q,z q) = 0
    change AnalyticAt ℝ (A.field F) (q,z q) at hf
    rw [square_first hf,hh,zero_mul,mul_zero]
  exact congrArg A.put (C.chart.recover hq (Metric.ball_subset_closedBall hb) hd)

variable {α : Type} {D : System α} (G : StateGraph D B) (H : StateGraph D A.rest)

theorem free_eq (h : H.push =ᶠ[A.rest.nearby] G.push ∘ ZeroGraph.embed S) : H.free = G.free := by
  obtain ⟨p,hp⟩ := ((A.rest.hits.eventually (eventually_bind.mp h))).exists
  have he : (H.free : B.X → X D.f) =ᶠ[𝓝 (B.x p)] G.free := by
    have ht : ContinuousAt (fun q : B.X => (q,A.y p)) (B.x p) := continuousAt_id.prodMk continuousAt_const
    exact (ht.eventually hp).mono fun z hz => congrArg Prod.fst hz
  apply ContinuousLinearEquiv.ext
  funext x
  have hh : AnalyticOnNhd ℝ H.free univ := fun x _ => H.free.analyticAt x
  exact hh.eqOn_of_preconnected_of_eventuallyEq (fun x _ => G.free.analyticAt x) isPreconnected_univ
    (mem_univ _) he (mem_univ x)

end Hilbert16.Insertion.Square

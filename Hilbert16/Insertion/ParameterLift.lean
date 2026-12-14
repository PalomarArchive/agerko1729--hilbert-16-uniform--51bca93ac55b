module

public import Hilbert16.Insertion.ParameterSolve

@[expose] public section

/-! Calibration and local recovery for the rescaled equation. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.Parameter.Solution
open Elimination Box Flags
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {a : Exponent (D.n+1)} {A : B.Axis} {F : B.Scalar} {m : ℕ} {C : A.Contacts F m}
  {P : Parameter} (V : Parameter.Solution P G a C)

theorem positive (z) : 0 < V.width z := G.W.pos a _

theorem height_limit : Tendsto V.height (P.axis A).rest.ranges (𝓝 0) := by
  have hh := V.small.mul ((continuous_snd.tendsto (P.axis A).rest.b).comp tendsto_snd)
  rw [zero_mul] at hh
  exact hh.congr' (Eventually.of_forall fun z => (V.height_eq z).symm)

theorem large : Tendsto V.input (P.axis A).rest.ranges (A.rest.ranges ×ˢ 𝓝 0) :=
  (P.lower_goes A).prodMk V.height_limit

theorem cont : ∀ᶠ z in (P.axis A).rest.ranges, ContinuousAt V.input z := by
  have hm : ∀ᶠ z in B.ranges, ContinuousAt (G.W.monomial a) z := by
    rw [G.mono]
    exact G.smooth.mono fun _ h => ((D.monomial_analytic a _).comp h).continuousAt
  filter_upwards [V.smooth,V.goes.eventually hm] with z h h'
  have hh : V.height = fun y => V.width y * y.2.2 := funext V.height_eq
  unfold input
  rw [hh]
  exact (P.lower A).continuous.continuousAt.prodMk ((h'.comp h.continuousAt).mul continuousAt_snd.snd)

theorem unique : ∀ᶠ i in atTop, ∀ᶠ z in 𝓝 ((P.axis A).rest.atHit i),
    V.project z = V.project ((P.axis A).rest.atHit i) → z = (P.axis A).rest.atHit i := by
  filter_upwards [(P.axis A).rest.hits.eventually V.same] with i hv
  filter_upwards [hv] with z hz he
  let t := (P.axis A).rest.atHit i
  have hw : V.height z = V.height t := hz.symm.trans ((congrArg (pivot C) he).trans hv.self_of_nhds)
  have hu : V.width z = V.width t := congrArg (G.W.monomial a) he
  rw [V.height_eq,V.height_eq,hu] at hw
  have hr := mul_left_cancel₀ (V.positive t).ne' hw
  have he' : A.put (P.lower A z,V.Z.box.root (z,0)) = A.put (P.lower A t,V.Z.box.root (t,0)) := he
  have hj := congrArg Prod.fst (A.injective he')
  have h₁ := congrArg Prod.fst hj
  have h₂ := congrArg Prod.snd hj
  exact Prod.ext h₁ (Prod.ext h₂ hr)

theorem point : ∀ᶠ z in (P.axis A).rest.ranges, ∀ᶠ y in 𝓝 z,
    A.put (C.chart.restore (V.input y)) = V.project y := by
  have he : A.field (pivot C) = vertical (A.field F) (m-1) := A.jets _
  let Z := fun z => V.Z.box.root (z,0)
  have ht : Tendsto Z (P.axis A).rest.ranges (𝓝 A.t) := V.Z.limit.comp (tendsto_id.prodMk tendsto_const_nhds)
  have ha := V.cont
  filter_upwards [V.large.eventually C.chart.large,ha,ht.eventually (Metric.ball_mem_nhds _ C.chart.pos),
    V.same,ZeroGraph.large V.Z] with z hz ha ht heq hV
  have hu : ContinuousAt Z z := (V.Z.box.analytic_root _ hV).continuousAt.comp
    (f := fun u => (u,0)) (continuousAt_id.prodMk continuousAt_const)
  filter_upwards [ha.eventually (C.chart.box.openSet.eventually_mem hz),
    hu.eventually (Metric.isOpen_ball.eventually_mem ht),heq] with y hy hb heq
  have hh : vertical (A.field F) (m-1) (P.lower A y,Z y) = V.height y := by rw [← he]; exact heq
  exact congrArg A.put (C.chart.recover hy (Metric.ball_subset_closedBall hb) hh)

theorem input_hit : ∀ᶠ i in atTop,
    V.input ((P.axis A).rest.atHit i) = (A.rest.atHit (P.σ i),A.w F m (P.σ i)) := by
  filter_upwards [V.hit,(P.axis A).rest.hits.eventually V.same] with i hi hv
  let z := (P.axis A).rest.atHit i
  have he : A.put (A.rest.atHit (P.σ i),A.z (P.σ i)) = B.atHit (P.σ i) := Prod.ext rfl (A.read_coords _)
  have he' : A.put (P.lower A z,V.Z.box.root (z,0)) = A.put (A.rest.atHit (P.σ i),A.z (P.σ i)) :=
    hi.trans he.symm
  have hx := congrArg Prod.fst (A.injective he')
  exact Prod.ext hx (hv.self_of_nhds.symm.trans ((congrArg (pivot C) hi).trans (read_pivot C _)))

def calibrated : Axis.Calibrated C (P.axis A).rest where
  σ := P.σ
  inc := P.inc
  forward := V.input
  width := V.width
  hit := V.input_hit
  continuous := (P.axis A).rest.hits.eventually V.cont
  unit := Eventually.of_forall fun _ => Eventually.of_forall fun z => (V.positive z).ne'
  unique := by
    filter_upwards [V.unique,(P.axis A).rest.hits.eventually V.point] with i hi he
    filter_upwards [hi,he] with z hz hj hv
    exact hz (hj.symm.trans ((congrArg (A.put ∘ C.chart.restore) hv).trans he.self_of_nhds))

theorem range : V.calibrated.Range where
  dim := (P.dim A).le
  fixed := Eventually.of_forall fun _ => rfl
  param := tendsto_snd.comp (tendsto_fst.comp (V.large.comp ((P.axis A).rest.slice_limit _)))
  height := tendsto_snd.comp (V.large.comp ((P.axis A).rest.slice_limit _))


theorem germ : V.calibrated.project =ᶠ[(P.axis A).rest.nearby] V.project := eventually_bind.mpr V.point

end Hilbert16.Insertion.Parameter.Solution

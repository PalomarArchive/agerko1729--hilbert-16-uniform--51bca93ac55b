module

public import Hilbert16.Insertion.GraphInsert

@[expose] public section

/-!
# Passing from a calling chart to the derivative centre

Off the working region the state may be extended by a
bounded function. On the working region the extension
agrees as a germ, including in all free directions.
-/

noncomputable section
open Function Filter Set Topology
open scoped Classical
namespace Hilbert16.Insertion.StateGraph
open Flags Elimination
variable {α : Type} {D : System α} {B J : Box} (G : StateGraph D B)

def sub (σ : ℕ → ℕ) (h : StrictMono σ) : StateGraph D (B.sub σ h) :=
  ⟨G.free,G.state,G.c,G.total,G.inputs,G.target,G.analytic,G.bounded,G.seeds⟩

theorem chart_sub (σ : ℕ → ℕ) (h : StrictMono σ) : (G.sub σ h).chart = G.chart.sub σ h := rfl

theorem exists_state (e : J.X ≃L[ℝ] X D.f) (he : Tendsto e J.free D.box.free)
    (h : D.Total) (u : J.X × J.Y → Y D.f) (c : Y D.f) (ht : Tendsto u J.ranges (𝓝 c))
    (ha : ∀ᶠ z in J.ranges, AnalyticAt ℝ u z) :
    ∃ H : StateGraph D J, H.free = e ∧ H.c = c ∧ ∀ᶠ z in J.ranges, H.state =ᶠ[𝓝 z] u := by
  let v := fun z => if u z ∈ Metric.ball c 1 then u z else c
  have hv : ∀ᶠ z in J.ranges, v =ᶠ[𝓝 z] u := by
    filter_upwards [ha,ht.eventually (Metric.ball_mem_nhds c one_pos)] with z hz hb
    filter_upwards [hz.continuousAt (Metric.isOpen_ball.mem_nhds hb)] with q hq
    exact ite_eq_left hq
  have hv' : ∀ z, v z ∈ Metric.closedBall c 1 := by
    intro z
    dsimp only [v]
    split
    · exact Metric.ball_subset_closedBall ‹_›
    exact Metric.mem_closedBall_self zero_le_one
  let H : StateGraph D J := ⟨e,v,c,h,he,ht.congr' (hv.mono fun _ hx => hx.self_of_nhds.symm),
    (ha.and hv).mono (fun _ hx => hx.1.congr hx.2.symm),
    fun _ => ⟨Metric.closedBall c 1,isCompact_closedBall _ _,Eventually.of_forall hv'⟩,∅⟩
  exact ⟨H,rfl,rfl,hv⟩

variable {A : B.Axis} {F : B.Scalar} {m : ℕ} (C : A.Contacts F m)

def embed := A.put ∘ C.chart.centre

theorem embed_goes : Tendsto (embed C) A.rest.ranges B.ranges :=
  A.put_limit.comp (tendsto_id.prodMk (C.chart.limit.comp (tendsto_id.prodMk tendsto_const_nhds)))

theorem embed_smooth : ∀ᶠ p in A.rest.ranges, AnalyticAt ℝ (embed C) p := by
  have hu : ∀ᶠ p in A.rest.ranges, (p,0) ∈ C.chart.U := (tendsto_id.prodMk tendsto_const_nhds) C.chart.large
  filter_upwards [hu] with p hp
  exact (A.analytic _).comp ((C.chart.analytic _ hp).comp (f := fun p => (p,0)) (analyticAt_id.prod analyticAt_const))

theorem lower : ∃ H : StateGraph D A.rest, H.c = G.c ∧
    ∀ᶠ p in A.rest.ranges, H.push =ᶠ[𝓝 p] G.push ∘ embed C := by
  have ha : ∀ᶠ z in A.rest.ranges, AnalyticAt ℝ (G.state ∘ embed C) z := by
    filter_upwards [embed_smooth C,(embed_goes C).eventually G.analytic] with z h k
    exact k.comp h
  obtain ⟨H,he,hc,hh⟩ := exists_state (J := A.rest) G.free G.inputs G.total _ G.c (G.target.comp (embed_goes C)) ha
  refine ⟨H,hc,hh.mono fun _ hx => hx.mono fun z hz => Prod.ext ?_ hz⟩
  exact DFunLike.congr_fun he z.1

theorem exists_site : ∃ S : Site G.chart F A m, S.C = C ∧ Admits S.lower ∧
    ∀ᶠ z in A.rest.ranges, ∀ a, ∃ b, S.W.monomial b =ᶠ[𝓝 z] G.W.monomial a ∘ embed C := by
  obtain ⟨H,_,hh⟩ := G.lower C
  let S : Site G.chart F A m := ⟨C,_,H.W⟩
  refine ⟨S,rfl,H.admits,hh.mono fun z hz a => ⟨a,?_⟩⟩
  change H.W.monomial a =ᶠ[𝓝 z] G.W.monomial a ∘ embed C
  rw [H.mono,G.mono]
  exact hz.mono fun q he => congrArg (D.W.monomial a) he

end Hilbert16.Insertion.StateGraph

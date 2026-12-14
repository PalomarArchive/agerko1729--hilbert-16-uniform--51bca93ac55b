module

public import Hilbert16.Flags.TraceAssign
public import Hilbert16.Flags.Freezing.TraceAssign

@[expose] public section

/-! Moving the arguments of a transfer action by bounded
germs of signed trees with the prescribed base values. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {a : Frame β} {n q : ℕ}
  {L : Layout f l n} {H : Layout a m q}
  {X Y E : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X] [LocallyCompactSpace X]
  {c : Fin (q+1) → X → ℂ} {x : X} {y : Y}

section
omit [NormedSpace ℝ Y] in
lemma JetTraceMap.prod [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : Point q X → E} {g : X → E} {U : Point q X → Y} {u : X → Y}
    (h : H.JetTraceMap c x F g) (k : H.JetTraceMap c x U u) :
    H.JetTraceMap c x (fun w => (F w,U w)) (fun w => (g w,u w)) := by
  intro p
  have hh := (h (p.comp (ContinuousLinearMap.inl ℂ E Y))).add
    (k (p.comp (ContinuousLinearMap.inr ℂ E Y)))
  have he (v : E) (z : Y) : p (v,0) + p (0,z) = p (v,z) := by rw [← map_add]; simp
  exact hh.congr (.of_forall fun _ => he _ _) (.of_forall fun _ => he _ _)

variable [IsScalarTower ℝ ℂ X] [ProperSpace X] [IsScalarTower ℝ ℂ Y] [FiniteDimensional ℂ Y]

omit [LocallyCompactSpace X] in
theorem UniformAction.jetMove [m.NeBot] {F : Point n Y → ℂ} {u : Y → ℂ}
    (h : L.UniformAction y F u) (R : L.RateMap H) (hR : R.Faithful) (hc : ∀ i,H.dep i → AnalyticAt ℂ (c i) x)
    {V : Point q X → Point q Y} {v : X → Point q Y}
    (hv : H.JetTraceMap c x V v) (he : v x = (0,y)) :
    H.JetTrace c x (fun w => F ((w.1 + (V w).1) ∘ R.index,(V w).2)) (fun z => u (v z).2) := by
  have : ProperSpace Y := FiniteDimensional.proper ℂ Y
  let r := fun w : X × Point q Y => ((w.1,(w.2.1,(0 : X))),w.2.2)
  have hr : AnalyticAt ℂ r (x,(0,y)) :=
    (analyticAt_fst.prod ((analyticAt_fst.comp analyticAt_snd).prod analyticAt_const)).prod
      (analyticAt_snd.comp analyticAt_snd)
  exact hv.assign he ((h R hR hc).input.pull (r := r) hr)

end

omit [NormedSpace ℝ Y] in
lemma TraceMap.prod [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : Point q X → E} {g : X → E} {U : Point q X → Y} {u : X → Y}
    (h : H.TraceMap c x F g) (k : H.TraceMap c x U u) :
    H.TraceMap c x (fun w => (F w,U w)) (fun w => (g w,u w)) := by
  intro p
  have hh := (h (p.comp (ContinuousLinearMap.inl ℂ E Y))).add
    (k (p.comp (ContinuousLinearMap.inr ℂ E Y)))
  have he (v : E) (z : Y) : p (v,0) + p (0,z) = p (v,z) := by rw [← map_add]; simp
  exact hh.congr (.of_forall fun _ => he _ _) (.of_forall fun _ => he _ _)

variable [IsScalarTower ℝ ℂ X] [ProperSpace X] [IsScalarTower ℝ ℂ Y] [FiniteDimensional ℂ Y]

omit [LocallyCompactSpace X] in
theorem UniformAction.move [m.NeBot] {F : Point n Y → ℂ} {u : Y → ℂ}
    (h : L.UniformAction y F u) (R : L.RateMap H) (hR : R.Faithful) (hc : ∀ i,H.dep i → AnalyticAt ℂ (c i) x)
    {V : Point q X → Point q Y} {v : X → Point q Y}
    (hv : H.TraceMap c x V v) (he : v x = (0,y)) :
    H.TraceValue c x (fun w => F ((w.1 + (V w).1) ∘ R.index,(V w).2)) (fun z => u (v z).2) := by
  have : ProperSpace Y := FiniteDimensional.proper ℂ Y
  let r := fun w : X × Point q Y => ((w.1,(w.2.1,(0 : X))),w.2.2)
  have hr : AnalyticAt ℂ r (x,(0,y)) :=
    (analyticAt_fst.prod ((analyticAt_fst.comp analyticAt_snd).prod analyticAt_const)).prod
      (analyticAt_snd.comp analyticAt_snd)
  exact hv.assign he ((h R hR hc).displaced.input.pull (r := r) hr)

end Hilbert16.Flags.Layout

namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α I : Type} {B : Box} {D : System α} {G : StateGraph D B}
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ} (h : G.Linked bg)
include h

lemma Linked.trace_tuple [Fintype I] {u : B.X × B.Y → I → ℝ} {v : I → ℝ}
    (hm : ∀ i, (fun w => u w i) ∈ (G.presented bg).ring)
    (ht : Tendsto u B.nearby (𝓝 v)) :
    ∃ U V, D.M.TraceMap bg (incline B.Y B.b) U V ∧ V (incline B.Y B.b) = (fun i => (v i : ℂ)) ∧
      U ∘ G.pointAt (incline B.Y) Prod.snd =ᶠ[B.nearby] fun w i => (u w i : ℂ) := by
  classical
  have hh := tendsto_pi_nhds.mp ht
  choose T hT he using fun i => h.probe.bounded_trim (hm i) (Box.bounded_of_limit ((hh i).mono_left B.ranges_le_nearby))
  refine ⟨fun w i => (T i).root w,fun z i => (T i).centerValue z,TraceMap.pi (fun i => (hT i).germ),?_,?_⟩
  · have : B.nearby.NeBot := (B.hits.mono_right B.ranges_le_nearby).neBot
    funext i
    exact tendsto_nhds_unique (((hT i).germ.limit.comp h.probe.interior).congr' (he i))
      (Complex.continuous_ofReal.continuousAt.tendsto.comp (hh i))
  exact (eventually_all.mpr he).mono fun _ he => funext he

end Hilbert16.Insertion.StateGraph

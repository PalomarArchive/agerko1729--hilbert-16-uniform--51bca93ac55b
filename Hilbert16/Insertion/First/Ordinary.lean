module

public import Hilbert16.Insertion.First.Core
public import Hilbert16.Insertion.ProgramRatio

@[expose] public section

/-! Bounded ordinary components can be estimated using their
linear coordinates, including the coordinate recovered by an implicit solve. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion

variable {V E H : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {l : Filter V} {q : Filter E} {f : V → E} {g : E → H}

theorem Core.finite_sum [CompleteSpace E] {ι : Type} (s : Finset ι) {u : ι → V → E}
    (h : ∀ i ∈ s, Core l (u i)) : Core l (fun z => ∑ i ∈ s, u i z) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact Core.const _
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Core.of_coordinates [FiniteDimensional ℝ E] (h : ∀ b : E →L[ℝ] ℝ, Core l (b ∘ f)) :
    Core l f := by
  let b := Module.finBasis ℝ E
  have he : f = fun z => ∑ i, (b.coord i).toContinuousLinearMap (f z) • b i :=
    funext fun z => (b.sum_repr _).symm
  rw [he]
  exact Core.finite_sum _ fun i _ => (h _).smul (Core.const _)

variable {K : GraphRules} {X Y : Vertex K} {p : Y.points → X.points}

theorem AffineCore.projection (d : K.Differential) (w : K.WidthRules)
    (hp : ∀ f ∈ K.algebra X.chart, f ∘ p ∈ K.algebra Y.chart)
    (ht : Tendsto p Y.box.ranges X.box.ranges)
    (L : Y.box.X →L[ℝ] X.box.X) (hf : ∀ z, (p z).1 = L z.1) : AffineCore Y.box.ranges p := by
  have hu : Core Y.box.ranges (Prod.snd ∘ p) := by
    apply Core.of_coordinates
    intro b
    have he := hp _ (K.ordinary X.graph X.good (b.analyticAt _))
    exact d.core w (.intro Y.graph Y.good he)
      (bounded_of_limit ((b.continuous.tendsto _).comp (tendsto_snd.comp ht)))
  have he : p = fun z => (L z.1,(p z).2) := funext fun z => Prod.ext (hf z) rfl
  rw [he]
  exact AffineCore.block (L.comp (ContinuousLinearMap.fst ℝ _ _)) hu

variable {α : Type} {B : Box} {D : System α} {G : StateGraph D B}
  {L : HitFloor} (P : GraphLift G (clock L))

theorem GraphLift.onto : Surjective P.fst := by
  obtain ⟨J,hJ⟩ := P.T.old_section
  intro z
  let v := J (G.free z,0)
  have he : P.T.add.first v.1 = G.free z := congrArg Prod.fst (hJ _)
  exact ⟨v.1,(congrArg G.free.symm he).trans (G.free.symm_apply_apply _)⟩

theorem GraphLift.push_core (h : Core B.ranges G.state) : AffineCore P.box.ranges P.push := by
  let q := (ContinuousLinearMap.snd ℝ B.Y P.T.add.Extra).comp (ContinuousLinearMap.snd ℝ P.box.X P.box.Y)
  have hc : Core P.box.ranges q := Core.clm q ((continuous_snd.tendsto P.box.b).comp tendsto_snd)
  exact .block (ContinuousLinearMap.fst ℝ _ _) (((h.pre P.old P.goes).pair hc).map P.T.add.fill)

theorem GraphLift.width_roots (h : Core B.ranges G.state) : BoundedRoots P.box.ranges P.liftWidth := by
  have ht := P.E.exponential_roots P.T.log_form (P.T.add.log_spec P.E.M.valid).1
    ((P.T.grows ((Reexpansion.time L).comp P.R.inc.tendsto_atTop) _).comp P.E.box.hits)
  exact (ht.boundedRoots _).along (P.push_core h) (P.graph.goes.mono_right (prod_mono P.E.box.thick.hx le_rfl))

end Hilbert16.Insertion

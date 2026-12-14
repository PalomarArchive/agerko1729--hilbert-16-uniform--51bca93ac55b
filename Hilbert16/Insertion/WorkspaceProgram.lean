module

public import Hilbert16.Insertion.WorkspaceRead

@[expose] public section

/-! Keep the differential formulas available on the active
independent variables at every floor seeing the widths. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Workspace
open Elimination Box Flags
variable {K : GraphRules} {B : Vertex K} {α : Type} {D : System α} (W : Workspace B D)
  {p : ℕ → W.Inputs} {σ : ℕ → ℕ} {hs : StrictMono σ}
  (T : W.slots.Transport (I := B.system.original) K W.widths (B.graph.sub σ hs) (W.physical ∘ p))
  (A : AddParams T.H T.good (fun i => (p (T.σ i)).2.2.2))

variable (L : HitFloor) (U : B.fields)

theorem read_calc (f) (hf : f ∈ W.inputs U) :
    Calculated A.H.chart L (pulled (T.output U) A.old) (f ∘ W.read T A) := by
  rcases hf with (((⟨u,hu,rfl⟩ | ⟨b,rfl⟩) | ⟨u,hu,rfl⟩) | ⟨a,ha,rfl⟩)
  · exact .input ⟨_,.inl ⟨u,hu,rfl⟩,funext fun z => congrArg u (W.read_original T A z).symm⟩
  · exact Calculated.ordinary (D := A.H.chart) (b.comp (W.stateEquiv T A).toContinuousLinearMap)
  · exact .input ⟨_,.inr ⟨u,hu,rfl⟩,funext fun z => congrArg u ((W.read_physical T A z).trans (A.agree z)).symm⟩
  have he : A.H.W.monomial a = (D.W.monomial a ∘ W.physical) ∘ W.read T A := by
    rw [A.H.mono,T.J.mono]
    exact funext fun z => congrArg (D.W.monomial a) (W.read_physical T A z).symm
  rw [← he]; exact Calculated.weight (D := A.H.chart) a ha

theorem read_program (hc : T.Carries (B.sub σ hs).good)
    (hu : ∀ u ∈ W.widths, (L.pull hs.tendsto_atTop).Visible (u ∘ W.physical ∘ p)) :
    Program K B L U (Vertex.of A.good) (pulled (W.inputs U) (W.read T A)) (σ ∘ T.σ) (W.original ∘ W.read T A) := by
  let M := L.pull hs.tendsto_atTop
  let N := M.pull T.inc.tendsto_atTop
  have h := Program.append hs (Program.sub B L U σ hs) (hc M U hu)
  have k := Program.append (hs.comp T.inc) h (A.program N (T.output U))
  have he : (id ∘ T.proj.old) ∘ A.old =ᶠ[A.box.nearby] W.original ∘ W.read T A :=
    Eventually.of_forall fun z => (W.read_original T A z).symm
  refine (k.germ he).after (hs.comp T.inc) ?_
  rintro _ ⟨f,hf,rfl⟩
  exact W.read_calc T A N U f hf

end Hilbert16.Insertion.Workspace

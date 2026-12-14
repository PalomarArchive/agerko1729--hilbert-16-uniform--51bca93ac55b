module

public import Hilbert16.Insertion.SurfaceSolve
public import Hilbert16.Insertion.RawBound

@[expose] public section

/-! Simultaneous cleared equations for a finite sequence
of solves, independent width insertions and parameters. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
namespace View
variable {Z : Vertex K} {σ : ℕ → ℕ} {T : Y.fields} {A : Z.fields} {J N : HitFloor}
  {g : Y.points → X.points} {q : Z.points → Y.points}
  {u : View B S X L U} {v : View B S Y J T} {w : View B S Z N A}
  {hb : Core B.box.ranges B.graph.state} {hs : ∀ f ∈ S, Core B.box.ranges f}

theorem Walk.surface (h : Walk B S hb hs u v σ g) : Nonempty u.Surface → Nonempty v.Surface := by
  induction h with
  | same _ h => exact fun s => ⟨s.some.same h⟩
  | sub _ σ hi => exact fun s => ⟨s.some.sub σ hi⟩
  | param _ P hp => exact fun s => ⟨s.some.parameter hb hs P hp⟩
  | slot _ P hp hv => exact fun s => ⟨s.some.slot hb hs P hp hv⟩
  | solve _ ht hh he hf hd hT =>
    obtain ⟨e⟩ := Equation.exists_eq hf
    exact fun s => ⟨s.some.solve hb hs ht hh he hf hd hT e⟩
  | append _ _ ih ik => exact fun s => ik (ih s)
  | germ _ _ ih => exact ih

theorem Surface.rank (s : u.Surface) : Module.finrank ℝ u.W.Inputs = Module.finrank ℝ X.points + Module.finrank ℝ s.E := by
  have hr := X.graph.free.toLinearEquiv.finrank_eq
  change Module.finrank ℝ (Insertion.X X.system.f × u.W.Ord) =
    Module.finrank ℝ (X.box.X × X.box.Y) + Module.finrank ℝ s.E
  rw [Module.finrank_prod,s.dim,Module.finrank_prod,hr,add_assoc]

theorem Surface.moderate (s : u.Surface) (hb : Core B.box.ranges B.graph.state) (hs : ∀ f ∈ S, Core B.box.ranges f) :
    L.Moderate (s.J ∘ X.box.atHit) :=
  Floor.moderate_operator (fun e => Floor.moderate_coords (fun a => u.moderate hb hs (s.cleared a e)))

end View

variable {T : Y.fields} {σ : ℕ → ℕ} {g : Y.points → B.points}

theorem Program.surface (p : Program K B L S Y T σ g)
    (hb : Core B.box.ranges B.graph.state) (hs : ∀ f ∈ S, Core B.box.ranges f) :
    ∃ v : View B S Y (L.pull p.reads.inc.tendsto_atTop) T,
      View.Walk B S hb hs (View.start B S L) v σ g ∧ v.address =ᶠ[Y.box.nearby] g ∧ Nonempty v.Surface := by
  obtain ⟨w,hw,he⟩ := p.view hb hs
  exact ⟨w,hw,he,hw.surface ⟨.start B S L⟩⟩

end Hilbert16.Insertion

module

public import Hilbert16.Insertion.SquareImage

@[expose] public section

/-! Every inserted width remains a visible joint divisor on
the final graph, including across a restriction which moves the hits. -/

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

def Widths (v : View B S X L U) := ∀ f ∈ v.W.widths, Divisor X.chart L (f ∘ X.graph.push)

theorem Walk.widths (d : K.WidthRules) (h : Walk B S hb hs u v σ g) : u.Widths → v.Widths := by
  induction h with
  | same => exact id
  | @sub X L U v σ hi =>
    intro h f hf
    exact (Program.sub X L U σ hi).reads.pull (h f hf) (L.pull hi.tendsto_atTop).visible_r
  | @param X L U v P hp =>
    intro h f hf
    exact (Program.param X L U P hp).reads.pull (h f hf) (L.pull P.inc.tendsto_atTop).visible_r
  | @slot X L U v J P hp hv =>
    rintro h f (⟨u,hu,rfl⟩ | rfl)
    · have he := (Program.slot X L U P hp hv).reads.pull (h u hu) (L.pull P.inc.tendsto_atTop).visible_r
      exact he.congr (Eventually.of_forall fun z => congrArg u (P.square z).symm)
    exact Divisor.of_signed (.intro P.graph hp (d.insert X.graph X.good J P).2.1) P.insert.mono hv
  | @solve X L U v A f t ht H hh he hf hd T hT =>
    intro h f ha
    have hu : f ∘ v.W.physical ∈ v.W.ring S := RawTerm.input (.inl (.inr ⟨f,ha,rfl⟩))
    have hm := hd _ hu ((h _ ha).congr (v.agree.symm.fun_comp f))
    exact hm.congr ((v.restrict hb hs ht hh he hf hd hT).agree.fun_comp f)
  | append _ _ ih ik => exact fun h => ik (ih h)
  | germ _ _ ih => exact ih

theorem Walk.starts_widths {L : HitFloor} {g : Y.points → B.points} (d : K.WidthRules)
    (h : Walk B S hb hs (start B S L) v σ g) : v.Widths := h.widths d (fun _ h => h.elim)

end View
end Hilbert16.Insertion

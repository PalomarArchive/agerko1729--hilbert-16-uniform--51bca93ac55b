module

public import Hilbert16.Insertion.Certificate.Carry
public import Hilbert16.Insertion.ViewSlot
public import Hilbert16.Insertion.ViewParam

@[expose] public section

/-! # Retaining parameters and inserting visible width slots -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
namespace View
variable (v : View B S X L U)
namespace Certified
variable {v} (h : v.Certified) (w : K.WidthRules)
include h w

theorem parameter (a : K.Parameters) (P : Parameter) (hp : K.good (P.graph X.graph)) :
    (v.parameter P hp).Certified := by
  have hr := (Program.param X L U P hp).reads
  have hk := (a X.graph X.good P).2
  refine ⟨?_,?_,v.certified_carry_trace hr v.W.param .rfl w hk h (v.paramInputs P hp) rfl⟩
  · rintro _ ⟨f,hf,rfl⟩; exact hk f (h.available f hf)
  rintro _ ⟨f,hf,rfl⟩
  exact v.certified_carry hr v.W.param .rfl w hk (h.terms f hf)

theorem slot {J : HitFloor} (P : GraphLift X.graph (clock J))
    (hp : K.good P.graph) (hv : (L.pull P.inc.tendsto_atTop).Visible (P.graph.chart.values P.liftWidth)) :
    (v.slot P hp hv).Certified := by
  have hr := (Program.slot X L U P hp hv).reads
  obtain ⟨_,hw,hk⟩ := w.insert X.graph X.good J P
  refine ⟨?_,?_,v.certified_carry_trace hr (v.W.slot (.one P)) (v.slot_drop P hp hv) w hk h (v.slotInputs P hp) rfl⟩
  · rintro _ (rfl|⟨f,hf,rfl⟩)
    · exact hw
    exact hk f (h.available f hf)
  rintro _ (rfl|⟨f,hf,rfl⟩)
  · have hu : P.T.width ∘ (v.slotW P).physical ∈ (v.slotW P).ring S :=
      RawTerm.input (.inl (.inr ⟨P.T.width,.inr rfl,rfl⟩))
    exact (Insertion.Certified.from_base hu).congr ((v.slot_agree P hp hv).fun_comp P.T.width)
  exact v.certified_carry hr (v.W.slot (.one P)) (v.slot_drop P hp hv) w hk (h.terms f hf)

end Certified
end View
end Hilbert16.Insertion


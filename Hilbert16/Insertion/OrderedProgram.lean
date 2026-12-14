module

public import Hilbert16.Insertion.OrderedSolve
public import Hilbert16.Insertion.Certificate.Steps
public import Hilbert16.Insertion.Plan.Inherits

@[expose] public section

/-! Successive solves in a program retain their order and the linear
projections onto all earlier numerator rows. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}

variable {T : Y.fields} {σ : ℕ → ℕ} {g : Y.points → X.points}
  (hb : Core B.box.ranges B.graph.state) (hs : ∀ f ∈ S, Core B.box.ranges f)
  (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
include hb hs d w a

set_option maxHeartbeats 1200000 in
theorem Program.ordered (p : Program K X L U Y T σ g) {v : View B S X L U} {s : v.Surface}
    (hv : v.Certified) (ho : s.Ordered) :
    ∃ v' : View B S Y (L.pull p.reads.inc.tendsto_atTop) T, ∃ t : v'.Surface,
      View.Walk B S hb hs v v' σ g ∧ v'.Certified ∧ t.Ordered ∧ Nonempty (s.Inherits t g) := by
  induction p with
  | evaluate _ _ _ _ he =>
    exact ⟨v.evaluate hb hs he,_,.same _ _,hv.evaluate hb hs d w he,ho.same _,⟨s.inherits_same _⟩⟩
  | sub _ _ _ σ hi => exact ⟨_,_,.sub _ _ _,hv.sub σ hi,ho.sub σ hi,⟨s.inherits_sub σ hi⟩⟩
  | param _ _ _ P hp => exact ⟨_,_,.param _ _ _,hv.parameter w a P hp,ho.parameter hb hs P hp,⟨s.inherits_parameter hb hs P hp⟩⟩
  | slot _ _ _ P hp hm => exact ⟨_,_,.slot _ _ _ _,hv.slot w P hp hm,ho.slot hb hs P hp hm,⟨s.inherits_slot hb hs P hp hm⟩⟩
  | root X L U hf ht hit hh he pull =>
    have hr := (Program.root X L U hf ht hit hh he pull).reads
    have hd := hr.preserves (R := v.W.ring S) (p := v.p) L.visible_r
    obtain ⟨e,hg⟩ := v.equation hb hs d w hv hf
    have hf' := v.clears hb hs hf
    let v' := v.root hb hs ht hh he hf hr
    refine ⟨v',s.solve hb hs ht hh he hf' hd v'.terms e,.solve v ht hh he hf' hd _,
      hv.root hb hs d w ht hh he hf hr pull,?_,⟨s.inherits_solve hb hs ht hh he hf' hd v'.terms e⟩⟩
    exact ho.solve hb hs d w e (v.certified_signed d w hv hf).mem hg hh he ht hf' hd v'.terms
  | append _ _ _ ih ik =>
    obtain ⟨v',t,hv',ht,ho,⟨i⟩⟩ := ih hv ho
    obtain ⟨v'',r,hw',hr,ho,⟨j⟩⟩ := ik ht ho
    exact ⟨v'',r,hv'.append hw',hr,ho,⟨i.append j⟩⟩
  | germ _ he ih =>
    obtain ⟨v',t,hv',ht,ho,⟨i⟩⟩ := ih hv ho
    exact ⟨v',t,hv'.germ he,ht,ho,⟨i.germ he⟩⟩

end Hilbert16.Insertion

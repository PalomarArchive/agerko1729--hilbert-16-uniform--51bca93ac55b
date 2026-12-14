module

public import Hilbert16.Insertion.ViewWalk

@[expose] public section

/-! Finite lower-dimensional programs have simultaneous differential
presentations by bounded leaves on independent inputs. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}

variable {T : Y.fields} {σ : ℕ → ℕ} {g : Y.points → X.points}
  (hb : Core B.box.ranges B.graph.state) (hs : ∀ f ∈ S, Core B.box.ranges f)

theorem Program.walk (hp : Program K X L U Y T σ g) (v : View B S X L U) :
    ∃ w : View B S Y (L.pull hp.reads.inc.tendsto_atTop) T, View.Walk B S hb hs v w σ g := by
  induction hp with
  | evaluate _ _ _ _ h => exact ⟨v.evaluate hb hs h,.same _ _⟩
  | sub _ _ _ σ hi => exact ⟨v.sub σ hi,.sub _ _ _⟩
  | param _ _ _ P hP => exact ⟨v.parameter P hP,.param _ _ _⟩
  | slot _ _ _ P hP hv => exact ⟨v.slot P hP hv,.slot _ _ _ _⟩
  | root X L U hf ht hit hh he pull =>
    have hr := (Program.root X L U hf ht hit hh he pull).reads
    exact ⟨v.root hb hs ht hh he hf hr,.solve v ht hh he (v.clears hb hs hf) (hr.preserves L.visible_r) _⟩
  | append _ _ _ ih ik =>
    obtain ⟨w,hw⟩ := ih v
    obtain ⟨z,hz⟩ := ik w
    exact ⟨z,hw.append hz⟩
  | germ _ he ih =>
    obtain ⟨w,hw⟩ := ih v
    exact ⟨w,hw.germ he⟩

theorem Program.view {g : Y.points → B.points} (hp : Program K B L S Y T σ g) :
    ∃ w : View B S Y (L.pull hp.reads.inc.tendsto_atTop) T,
      View.Walk B S hb hs (View.start B S L) w σ g ∧ w.address =ᶠ[Y.box.nearby] g := by
  obtain ⟨w,hw⟩ := hp.walk hb hs (View.start B S L)
  exact ⟨w,hw,by simpa only [View.start_address,id_comp] using hw.projects.2⟩

end Hilbert16.Insertion

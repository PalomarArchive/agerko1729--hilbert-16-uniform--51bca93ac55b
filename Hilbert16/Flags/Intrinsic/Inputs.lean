module

public import Hilbert16.Flags.MobileAction
public import Hilbert16.Flags.Intrinsic.Source

@[expose] public section

/-! The initial channel ring uses regular coefficients and
independently displaced, explicitly tested transfer inputs. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α : Type} {B : Box} {D : System α} {G : StateGraph D B} {f : B.X × B.Y → ℂ}

lemma Source.mobile (hf : G.Source f) (hm : G.Motion) : G.MobileValue f := by
  induction hf with
  | input h => exact .input h
  | constant c => exact .constant c
  | real h => exact .real (hm.regular h)
  | add _ _ ih ik => exact ih.add ik
  | mul _ _ ih ik => exact ih.mul ik
  | congr _ he ih => exact ih.congr he

end Hilbert16.Insertion.StateGraph

namespace Hilbert16.Interior.Bridge
open Insertion Elimination
variable {n : ℕ} {z : ℕ → Fin n → ℝ} (C : Flagged z)

lemma regular_sourceRing {f : C.box.Scalar} (hf : C.weights.Regular f) :
    f ∈ (baseGraph C).sourceRing := by
  rw [← base_weight] at hf
  exact .real hf

def sourceRings : Rings := ⟨fun C => (baseGraph C).sourceRing,@regular_sourceRing⟩

theorem source_le_mobile : sourceRings.ring C ≤ mobileRings.ring C := by
  intro f hf
  have hm := StateGraph.motion_initial (System.total_start C)
  exact (StateGraph.linked_initial (System.total_start C)).approximates.mobile_full hm
    (StateGraph.Source.mobile hf hm)

lemma Atom.Channels.mobile {a : Atom} (h : a.Channels sourceRings) : a.Channels mobileRings := by
  intro n z C q hq l p
  obtain ⟨f,hf,he⟩ := h C q hq l p
  exact ⟨f,source_le_mobile C hf,he⟩

end Hilbert16.Interior.Bridge

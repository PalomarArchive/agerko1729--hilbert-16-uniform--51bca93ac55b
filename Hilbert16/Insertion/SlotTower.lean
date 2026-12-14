module

public import Hilbert16.Insertion.PortableSlot

@[expose] public section

/-! The width slots of a finite chain, with arbitrary changes of
ordinary graphs between successive insertions. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Flags Reexpansion

inductive SlotTower : ∀ {α β} {D : System α} {E : System β},
    Slots D E → Set (Space E.f → ℝ) → Prop
  | empty {α} (D : System α) : SlotTower (Slots.empty D) ∅
  | one {α} {D : System α} {B : Box} {G : StateGraph D B} {L : HitFloor}
      (P : GraphLift G (clock L)) : SlotTower P.slots {P.T.width}
  | append {α β γ} {D : System α} {E : System β} {F : System γ}
      {S : Slots D E} {T : Slots E F} {U V} (h : SlotTower S U) (k : SlotTower T V) :
      SlotTower (S.append T) (T.extended U V)

namespace SlotTower
variable {α β : Type} {D : System α} {E : System β} {S : Slots D E} {U : Set (Space E.f → ℝ)}
  (h : SlotTower S U) {K : GraphRules}
include h

theorem portable (W : K.WidthRules) : S.Portable K U := by
  induction h with
  | empty => exact Slots.portable_empty _
  | one P => exact P.portable W
  | append _ _ ih ik => exact ih.append ik

theorem finite : U.Finite := by
  induction h with
  | empty => exact finite_empty
  | one _ => exact finite_singleton _
  | append _ _ ih ik => exact (ih.image _).union ik

theorem moved (W : K.WidthRules) {I : D.Copy} {B : Box} (G : StateGraph I.sys B)
    (hg : K.good G) {p : ℕ → Space E.f} {c : Y E.f}
    (ht : Tendsto p atTop (E.box.drift ×ˢ 𝓝 c))
    (he : ∀ i, S.old (p i) = G.push (B.atHit i)) :
    Nonempty (S.Transport K U G p) :=
  h.portable W G hg p (E.in_vicinity ht).some he

end SlotTower
end Hilbert16.Insertion

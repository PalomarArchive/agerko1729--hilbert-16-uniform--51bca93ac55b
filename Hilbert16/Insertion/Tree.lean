module

public import Hilbert16.Insertion.Placement

@[expose] public section

/-!
# Inserting the floor after the lower decisions

Only the chart at a small-monomial exit needs the
insertion property for this real reference argument.
In particular every full saturated chart has it.
-/

noncomputable section
open Function Filter Topology
namespace Hilbert16.Insertion
open Elimination Box Reexpansion Reexpansion.External

def Admits (B : Chart) : Prop := ∀ L : HitFloor, ∃ D : Chart, ∃ T : Insert B.box L D,
  ∀ a, D.Monomial (B.W.monomial a ∘ T.old)

theorem System.admits {α : Type} (B : System α) : Admits B.chart := by
  intro L
  obtain ⟨T⟩ := extension B (clock L)
  exact ⟨T.E.chart,T.insert,T.old_monomial⟩

theorem flagged_admits {ι : Type} [Fintype ι] {a : ℕ → ι → ℝ} (C : Flagged a) :
    Admits ⟨C.box,_,C.weights⟩ := by
  have hz : (System.start C).W.Z = C.weights.Z := funext fun i => System.start_node C i.rev
  have he : (System.start C).W = C.weights := by
    exact Scales.equal hz rfl
  have h := (System.start C).admits
  change Admits ⟨C.box,_,(System.start C).W⟩ at h
  rwa [he] at h

variable {P : Language}

theorem terminals (h : ∀ B F, P.normal B F → Admits B) : Terminals P Placeable where
  zero := placeable_zero
  small := by
    intro B F H L hd _
    obtain ⟨D,T,ht⟩ := h B _ hd L
    exact ⟨D,T,.inr (ht _)⟩
  raised := by
    intro B A L T K C j h t ht
    let V := T.step C j h
    let S : Residual ℝ := ⟨V.residual,0,V.lim⟩
    exact S.placeable ht

variable {B : Chart} {F : B.Scalar} {L : HitFloor}

theorem from_tree (ht : Terminals P Placeable) (h : P.Skeleton B F L) (ha : Spreads B.box F) (k : ℕ) :
    ∃ D : Chart, ∃ T : Insert B.box L D, Estimate T F k := by
  obtain ⟨T,D,U,hu⟩ := pending_with ht h ha k
  exact ⟨D,complete T U hu,estimate T U hu⟩

theorem from_centre {A : B.box.Axis} {m : ℕ} {S : Site B F A m} {hw : L.Visible S.w}
    (ht : Terminals P Placeable) (h : P.Skeleton S.lower S.C.H (S.floor hw)) :
    ∃ D : Chart, ∃ T : Insert A.rest (S.floor hw) D, Estimate T S.C.H (2*m.factorial) :=
  from_tree ht h (spreads (analytic_mass S.C)) (2*m.factorial)

end Hilbert16.Insertion

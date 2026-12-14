module

public import Hilbert16.Insertion.TransportLift
public import Hilbert16.Insertion.NearIndices

@[expose] public section

/-! A saturated layout with different anchors and the same scale nodes. -/

noncomputable section
open Function Filter Set Topology
open scoped Classical
namespace Hilbert16.Insertion
open Elimination Flags
variable {α : Type} {D : System α}

structure System.Copy (D : System α) where
  x : ℕ → α
  M : Layout D.f (map x atTop) D.n
  full : Full D.f (map x atTop)
  same : ∀ i, M.scale i = D.M.scale i

abbrev System.original (D : System α) : D.Copy := ⟨D.x,D.M,D.full,fun _ => rfl⟩

namespace System.Copy
variable (I : D.Copy)

abbrev sys : System α := ⟨D.f,I.x,D.n,I.M,I.full⟩

theorem node (i) : I.sys.node i = D.node i := by
  have h := I.sys.spec i
  change Represents D.f (I.M.scale i) (I.sys.node i) at h
  rw [I.same] at h
  exact D.equal h (D.spec i)

theorem mono (a : Exponent (D.n+1)) : I.sys.W.monomial a = D.W.monomial a := by
  have he : I.sys.W.Z = D.W.Z := funext fun j => I.node j.rev
  exact congrArg (fun (Z : Fin (D.n+1) → Space D.f → ℝ) z =>
    Real.exp (-(∑ i, ofLex a i • Z i) z)) he

abbrev trans (J : I.sys.Copy) : D.Copy := ⟨J.x,J.M,J.full,fun i => (J.same i).trans (I.same i)⟩

end System.Copy

abbrev Reanchor.copy {q} (R : Reanchor D q) : D.Copy :=
  ⟨R.x,R.shifted.M,R.shifted.full,fun _ => rfl⟩

end Hilbert16.Insertion

module

public import Hilbert16.Interior.SceneSystem
public import Hilbert16.Interior.SceneSingle
public import Hilbert16.Interior.Partition

@[expose] public section

/-!
# The generic scalar alternatives for arbitrary polynomial fields

A stationary affine state, a regular box with at most a
simple limiting root, or simultaneous dominant powers in
the numerator and denominator. In each alternative the
equation is exact on open parameter fibres.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Dulac

theorem classify {d : ℕ} (U : Generic (RegularField d)) :
    Nonempty (Stationary U RegularField.V) ∨ Nonempty (Regular U RegularField.V) ∨
      Nonempty (Monomial U RegularField.V) := by
  let f := fun p : RegularField d => data d p.val.1 p.val.2
  have he : Connector.system ∘ f = RegularField.V := funext fun p =>
    data_correct p.property.1 p.property.2.1
  have hn (p) : ¬ Poles.Vertical (f p).1 :=
    Poles.nonvertical p.property.2.2 (fun z => congrArg Prod.fst (congrFun (congrFun he p) z))
  have h := classify_system U f hn
  rw [he] at h
  rcases h with (h|h|h)|h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (h.map Annular.monomial))
  exact .inr (.inr h)

end Hilbert16.Interior.Scene


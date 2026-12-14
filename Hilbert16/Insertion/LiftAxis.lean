module

public import Hilbert16.Insertion.GraphInsert

@[expose] public section

/-! A direction in the original ordinary block remains transverse after insertion. -/

noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Insertion.GraphLift
open Elimination
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B} {w : ℕ → ℝ}
  (P : GraphLift G w) (A : B.Axis)

def extend : ((A.E × P.T.add.Extra) × ℝ) ≃ₗ[ℝ] (B.Y × P.T.add.Extra) where
  toFun q := (A.e (q.1.1,q.2),q.1.2)
  invFun q := (((A.e.symm q.1).1,q.2),(A.e.symm q.1).2)
  left_inv q := by simp
  right_inv q := by simp
  map_add' u v := Prod.ext (A.e.map_add (u.1.1,u.2) (v.1.1,v.2)) rfl
  map_smul' r v := Prod.ext (A.e.map_smul r (v.1.1,v.2)) rfl

abbrev axis : P.box.Axis :=
  ⟨A.E × P.T.add.Extra,(P.extend A).toContinuousLinearEquiv,(A.origin,0)⟩

def lower : (P.axis A).rest.X × (P.axis A).rest.Y →L[ℝ] A.rest.X × A.rest.Y :=
  (P.fst.comp (ContinuousLinearMap.fst _ _ _)).prod
    ((ContinuousLinearMap.fst _ _ _).comp (ContinuousLinearMap.snd _ _ _))

theorem square_axis (u : (P.axis A).rest.X × (P.axis A).rest.Y) (v : ℝ) :
    P.old ((P.axis A).put (u,v)) = A.put (P.lower A u,v) := rfl

theorem time : (P.axis A).t = A.t := rfl

theorem lower_goes : Tendsto (P.lower A) (P.axis A).rest.ranges A.rest.ranges :=
  (P.inputs.comp tendsto_fst).prodMk ((continuous_fst.tendsto _).comp tendsto_snd)

theorem rest_dim : (P.axis A).rest.dim ≤ B.dim :=
  Nat.le_of_add_le_add_right ((P.axis A).dim.le.trans P.dim)

end Hilbert16.Insertion.GraphLift

module

public import Hilbert16.Insertion.StateGraph
public import Hilbert16.Insertion.Extra

@[expose] public section

/-!
# Inserting a free width in the presence of solved centres

Only the extra coordinates of the enlarged layout are
appended to the independent ordinary state.
-/

noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Insertion
open Flags Elimination
variable {α : Type} {D : System α} {B : Box}

structure GraphLift (G : StateGraph D B) (w : ℕ → ℝ) where
  R : Reanchor D (G.push ∘ B.atHit)
  T : Extension R.shifted (w ∘ R.σ)

theorem StateGraph.exists_lift (G : StateGraph D B) (w : ℕ → ℝ) : Nonempty (GraphLift G w) := by
  obtain ⟨R⟩ := G.reanchor
  obtain ⟨T⟩ := extension R.shifted (w ∘ R.σ)
  exact ⟨R,T⟩

namespace GraphLift
variable {G : StateGraph D B} {w : ℕ → ℝ} (P : GraphLift G w)

abbrev E := P.T.E
def σ := P.R.σ ∘ P.T.σ
theorem inc : StrictMono P.σ := P.R.inc.comp P.T.inc

abbrev box : Box :=
  { X := P.E.box.X, freeX := P.E.box.freeX, Y := B.Y × P.T.add.Extra,
    free := P.E.box.free, x := P.E.box.x, hx := P.E.box.hx,
    b := (B.b,P.T.add.take P.E.box.b),
    y := fun i => (B.y (P.σ i),P.T.add.take (P.E.box.y i)),
    hy := (B.hy.comp P.inc.tendsto_atTop).prodMk_nhds ((P.T.add.take.continuous.tendsto _).comp P.E.box.hy) }

theorem dim : P.box.dim ≤ B.dim + 1 := by
  change Module.finrank ℝ (B.Y × P.T.add.Extra) ≤ _
  rw [Module.finrank_prod]
  exact Nat.add_le_add_left P.T.dim_extra _

def fst : P.box.X →L[ℝ] B.X := G.free.symm.toContinuousLinearMap.comp P.T.add.first
def old : P.box.X × P.box.Y →L[ℝ] B.X × B.Y :=
  (P.fst.comp (ContinuousLinearMap.fst _ _ _)).prod
    ((ContinuousLinearMap.fst _ _ _).comp (ContinuousLinearMap.snd _ _ _))

def state (z : P.box.X × P.box.Y) := P.T.add.fill (G.state (P.old z),z.2.2)
def push (z : P.box.X × P.box.Y) := (z.1,P.state z)

theorem square (z) : P.T.old (P.push z) = G.push (P.old z) :=
  Prod.ext (G.free.apply_symm_apply _).symm (P.T.add.project_fill _ _)

theorem anchor (i) : P.T.old (P.E.box.atHit i) = G.push (B.atHit (P.σ i)) :=
  (P.T.hit i).trans (P.R.hit _)

theorem fixed (i) : P.fst (P.box.x i) = B.x (P.σ i) :=
  (congrArg G.free.symm (congrArg Prod.fst (P.anchor i))).trans (G.free.symm_apply_apply _)

theorem hit (i) : P.old (P.box.atHit i) = B.atHit (P.σ i) := Prod.ext (P.fixed i) rfl

theorem at_state (i) : P.push (P.box.atHit i) = P.E.box.atHit i := by
  have hh : P.T.add.second (P.E.box.y i) = G.state (B.atHit (P.σ i)) := congrArg Prod.snd (P.anchor i)
  refine Prod.ext rfl ?_
  change P.T.add.fill (G.state (P.old (P.box.atHit i)),P.T.add.take (P.E.box.y i)) = _
  rw [P.hit,← hh]
  exact P.T.add.fill_take _

theorem inputs : Tendsto P.fst P.box.free B.free := by
  rw [show P.box.free = map P.box.x atTop from rfl,tendsto_map'_iff]
  exact (B.hx.comp P.inc.tendsto_atTop).congr' (Eventually.of_forall fun i => (P.fixed i).symm)

theorem approach (y : P.box.Y) : Tendsto P.old (P.box.free ×ˢ 𝓝 y) (B.free ×ˢ 𝓝 y.1) :=
  (P.inputs.comp tendsto_fst).prodMk ((continuous_fst.tendsto _).comp tendsto_snd)

theorem goes : Tendsto P.old P.box.ranges B.ranges := P.approach P.box.b

end GraphLift
end Hilbert16.Insertion

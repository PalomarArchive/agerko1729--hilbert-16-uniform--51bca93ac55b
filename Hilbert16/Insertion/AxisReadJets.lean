module

public import Hilbert16.Insertion.UnscaledTower

@[expose] public section

/-! Horizontal derivatives at a transverse height that can
depend on the anchor. The height is held fixed for differentiation. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination.Box.Axis
open Reexpansion
variable {B : Box} (A : B.Axis) {ι : Type*} {l : Filter ι}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def plane (t : ℝ) (u : A.rest.X × A.rest.Y) := A.put (u,t)
def horizontalD := A.turn.comp (ContinuousLinearMap.inl ℝ (A.rest.X × A.rest.Y) ℝ)

theorem plane_deriv (u) (t) : HasFDerivAt (A.plane t) A.horizontalD u :=
  (A.has_put _).comp u ((hasFDerivAt_id u).prodMk (hasFDerivAt_const t u))

theorem plane_jets {D : Floor l} {q : ι → A.rest.X × A.rest.Y} {u : ι → ℝ}
    {f g : ι → B.X × B.Y → E} {k : ℕ}
    (h : Jets D (fun i => A.plane (u i) (q i)) (fun i => A.plane (u i) (q i)) k f g) :
    Jets D q q k (fun i => f i ∘ A.plane (u i)) (fun i => g i ∘ A.plane (u i)) := by
  let v := fun i => A.plane (u i)
  have ha : Near l q v := Eventually.of_forall fun _ => Eventually.of_forall fun _ => (A.plane_deriv _ _).differentiableAt
  have he : derivative v = fun _ _ => A.horizontalD := funext fun _ => funext fun _ => (A.plane_deriv _ _).fderiv
  cases k with
  | zero => exact h
  | succ k =>
    have hd : Jets D q q k (derivative v) (derivative v) := by rw [he]; exact Jets.const _
    exact Jets.comp_succ (f := v) (g := v) h ha ha hd

theorem freeze_plane {F : B.Scalar} {m : ℕ} (C : A.Contacts F m) (t) :
    Insertion.freeze C ∘ A.plane t = Insertion.StateGraph.embed C := by
  funext z
  change Insertion.StateGraph.embed C (z.1,(A.coords (A.read (z.2,t))).1) = _
  rw [A.coords_read]

end Hilbert16.Elimination.Box.Axis

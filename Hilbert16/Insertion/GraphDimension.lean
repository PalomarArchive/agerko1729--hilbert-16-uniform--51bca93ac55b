module

public import Hilbert16.Insertion.RegularLift

@[expose] public section

/-! Full dimension on the visible branch after solving one regular equation. -/

noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Insertion
open Elimination
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B} {w : ℕ → ℝ}

def rank (B : Box) := Module.finrank ℝ (B.X × B.Y)

theorem Addition.extra_rank {f : Flags.Frame α} {g : Flags.Frame (α × ℝ)} (h : Addition f g) :
    Module.finrank ℝ (Y g) = Module.finrank ℝ (Y f) + Module.finrank ℝ h.Extra := by
  have he : Bijective h.fill := by
    refine ⟨?_,fun v => ⟨_,h.fill_take v⟩⟩
    rintro ⟨x,u⟩ ⟨y,v⟩ hh
    exact Prod.ext (by simpa only [h.project_fill] using congrArg h.second hh)
      (by simpa only [h.take_fill] using congrArg h.take hh)
  rw [← (LinearEquiv.ofBijective h.fill.toLinearMap he).finrank_eq,Module.finrank_prod]

theorem GraphLift.full_rank (P : GraphLift G w) : rank P.box = rank B + 1 := by
  have hr := (P.T.add.regular P.R.shifted.M.valid P.E.M.valid P.T.projects P.R.shifted.full).1
  have hg := G.free.toLinearEquiv.finrank_eq
  change Module.finrank ℝ (Space P.E.f) = Module.finrank ℝ (Space D.f × ℝ) at hr
  simp only [Space,Module.finrank_prod,Module.finrank_self] at hr
  have hh : Module.finrank ℝ (Y P.E.f) = Module.finrank ℝ (Y D.f) + Module.finrank ℝ P.T.add.Extra :=
    P.T.add.extra_rank
  change Module.finrank ℝ (X P.E.f × (B.Y × P.T.add.Extra)) = Module.finrank ℝ (B.X × B.Y) + 1
  simp only [Module.finrank_prod]
  omega

theorem rank_axis (A : B.Axis) : rank A.rest + 1 = rank B := by
  rw [rank,rank,Module.finrank_prod,Module.finrank_prod]
  change Module.finrank ℝ B.X + A.rest.dim + 1 = Module.finrank ℝ B.X + B.dim
  rw [Nat.add_assoc,A.dim]

theorem GraphLift.solved_rank (P : GraphLift G w) (A : B.Axis) : rank (P.axis A).rest = rank B :=
  Nat.add_right_cancel ((rank_axis _).trans P.full_rank)

end Hilbert16.Insertion

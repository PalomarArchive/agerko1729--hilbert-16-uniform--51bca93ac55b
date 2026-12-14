module

public import Hilbert16.Insertion.First.Close
public import Hilbert16.Insertion.Cursor

@[expose] public section

/-! Linear inputs of a replay above the first solution.
Optional controls follow the transverse coordinate in the
retained ordinary block. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) {α : Type} {D : System α}
    (W : Workspace C.lower D) (c : W.slots.V × W.P) (σ : ℕ → ℕ)
    (hs : StrictMono σ) (x : ℕ → (C.upper W).Inputs)


namespace Start
variable {C W c σ hs x} (P : C.Start W c σ hs x)


namespace Return
variable {P} (S : P.Return)

variable {V H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    {u : ℕ → H} (T : AddParams S.Y.graph S.Y.good u)

abbrev setup : W.Setup S.Y := ⟨S.Extra,S.free,S.ordinary⟩

abbrev added : W.Setup (Vertex.of T.good) where
  Extra := S.Extra × H
  free := S.free.comp T.free.toContinuousLinearMap
  ordinary := (T.split.trans (S.ordinary.prodCongr (.refl ℝ H))).trans
    (ContinuousLinearEquiv.prodAssoc ℝ _ _ _)

theorem setup_project : S.setup.project = S.rest := rfl

theorem added_project : (S.added T).project = S.rest.comp T.old := by
  refine ContinuousLinearMap.ext fun z => ?_
  rw [ContinuousLinearMap.comp_apply,T.exact_old]
  rfl

theorem added_extra (z) : (S.added T).extra z = (S.setup.extra (T.old z),T.control z) := by
  rw [T.exact_old]; rfl

theorem original_free (z : S.Y.points) : (S.original z).1 = W.project (S.free z.1) := by
  change ((C.upper W).original (S.p z)).1 = _
  rw [S.factor,C.raise_original]
  rfl

theorem original_rest (z : S.Y.points) : (A.unpack (S.original z)).1 = W.original (S.rest z) := by
  change (A.unpack ((C.upper W).original (S.p z))).1 = _
  rw [S.factor,C.raise_original]
  exact congrArg Prod.fst (A.injective (A.put_unpack _))

theorem outer_rank : Module.finrank ℝ S.Y.box.X + Module.finrank ℝ S.Extra = Module.finrank ℝ (Insertion.X D.f) + 1 := by
  have h := S.rank_eq
  have he : Module.finrank ℝ S.Y.box.Y = Module.finrank ℝ (W.Ord × S.Extra) :=
    S.ordinary.toLinearEquiv.finrank_eq
  change rank S.Y.box = Module.finrank ℝ ((Insertion.X D.f × W.Ord) × ℝ) at h
  simp only [rank,Module.finrank_prod,Module.finrank_self] at he h
  omega

theorem cursor_rank (Q : S.setup.Cursor V) :
    rank Q.Z.box = Module.finrank ℝ (Insertion.X D.f × V) + 1 := by
  have he : Module.finrank ℝ Q.Z.box.Y = Module.finrank ℝ (V × S.Extra) := Q.ordinary.toLinearEquiv.finrank_eq
  have hh := Q.first.toLinearEquiv.finrank_eq
  have hs := S.outer_rank
  simp only [rank,Module.finrank_prod] at he ⊢
  omega

theorem added_rank (Q : (S.added T).Cursor V) :
    rank Q.Z.box = Module.finrank ℝ (Insertion.X D.f × V) + Module.finrank ℝ H + 1 := by
  have he : Module.finrank ℝ Q.Z.box.Y = Module.finrank ℝ (V × S.Extra × H) := Q.ordinary.toLinearEquiv.finrank_eq
  have hh := (Q.first.trans T.free).toLinearEquiv.finrank_eq
  have hs := S.outer_rank
  simp only [rank,Module.finrank_prod] at he ⊢
  omega
end Return

end Start
end Hilbert16.Insertion.Vertex.Centre


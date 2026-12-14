module

public import Hilbert16.Insertion.First.Output

@[expose] public section

/-! Dimension and inverse of the replayed coordinate map. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion

namespace Workspace.Setup.Cursor
variable {K : GraphRules} {B Y : Vertex K} {α : Type} {D : System α} {W : Workspace B D}
    {V H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {M : W.Setup Y} (Q : M.Cursor V) {L : HitFloor} {U : Y.fields}
    {J : ℕ → Q.Z.points →L[ℝ] H}

theorem inverse (pr : Program K Y L U Q.Z (pulled U Q.forward) id Q.forward)
    (hc : Controls L J (fderiv ℝ Q.forward ∘ Q.Z.box.atHit)) :
    Controls L J (fun _ => ContinuousLinearMap.id ℝ Q.Z.points) := by
  refine hc.affine_inverse (b := Q.recover) (w := -Q.offset)
    ((Q.Z.box.hits.eventually pr.path.choose.smooth).mono fun _ hi => hi.differentiableAt) ?_
  exact .of_forall fun _ => .of_forall fun z => (eq_sub_iff_add_eq.mpr (Q.identity z)).trans (sub_eq_add_neg ..)

end Workspace.Setup.Cursor
end Hilbert16.Insertion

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

variable {b : Exponent (D.n+1)} (h : S.Bounded b) (Q : S.setup.Cursor V)

abbrev finalAxis : Q.Z.box.Axis :=
  ⟨V,(Q.ordinary.trans ((ContinuousLinearEquiv.refl ℝ V).prodCongr
    (LinearEquiv.ofBijective S.coord.toLinearMap h.2.2.1).toContinuousLinearEquiv)).symm,0⟩

abbrev background : Q.Z.box.Y →L[ℝ] V := (ContinuousLinearMap.fst ℝ V S.Extra).comp Q.ordinary.toContinuousLinearMap

theorem final_coords (y) : (S.finalAxis h Q).coords y = (S.background Q y,S.coord (Q.ordinary y).2) := by
  unfold Axis.coords
  change (S.finalAxis h Q).e.symm (y - 0) = _
  rw [sub_zero]
  rfl

theorem final_dir : S.background Q (S.finalAxis h Q).dir = 0 := by
  have ht := congrArg Prod.fst (S.final_coords h Q ((S.finalAxis h Q).e (0,1)))
  change ((S.finalAxis h Q).e.symm ((S.finalAxis h Q).e (0,1)-0)).1 = _ at ht
  rw [sub_zero,(S.finalAxis h Q).e.symm_apply_apply] at ht
  exact ht.symm

theorem final_ratio : S.ratio ∘ Q.forward = JetTest.coord (S.finalAxis h Q) ∘ Prod.snd := by
  funext z
  change S.shift + S.coord (S.setup.extra (Q.forward z)) = ((S.finalAxis h Q).coords z.2).2
  rw [S.final_coords,Q.extra,h.2.1,zero_add]

theorem output_transverse {L : HitFloor} {U : S.Y.fields}
    (pr : Program K S.Y L U Q.Z (pulled U Q.forward) id Q.forward) :
    JetTest.Transverse (S.finalAxis h Q) ((pivot C.C ∘ S.outputMap Q.forward) / S.outputWidth Q.forward) := by
  have ht := S.output_germ pr
  rw [S.final_ratio h Q] at ht
  exact ht

theorem final_rank {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hr : Module.finrank ℝ W.Inputs = Module.finrank ℝ (C.lower.points × E))
    (hd : Module.finrank ℝ W.Ord = Module.finrank ℝ V + Module.finrank ℝ E) :
    rank Q.Z.box = rank X.box := by
  change Module.finrank ℝ (Insertion.X D.f × W.Ord) = Module.finrank ℝ (C.lower.points × E) at hr
  rw [Module.finrank_prod,hd,Module.finrank_prod] at hr
  rw [S.cursor_rank Q,Module.finrank_prod,← rank_axis A]
  change _ = Module.finrank ℝ C.lower.points + 1
  omega

theorem final_added_rank {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : RowSplit E) {u : ℕ → r.Extra} (T : AddParams S.Y.graph S.Y.good u) (R : (S.added T).Cursor V)
    (hr : Module.finrank ℝ W.Inputs = Module.finrank ℝ (C.lower.points × r.Exact))
    (hd : Module.finrank ℝ W.Ord = Module.finrank ℝ V + Module.finrank ℝ E) :
    rank R.Z.box = rank X.box := by
  change Module.finrank ℝ (Insertion.X D.f × W.Ord) = Module.finrank ℝ (C.lower.points × r.Exact) at hr
  rw [Module.finrank_prod,hd,Module.finrank_prod,r.eqv.toLinearEquiv.finrank_eq,Module.finrank_prod] at hr
  rw [S.added_rank T R,Module.finrank_prod,← rank_axis A]
  change _ = Module.finrank ℝ C.lower.points + 1
  omega
end Return

end Start
end Hilbert16.Insertion.Vertex.Centre


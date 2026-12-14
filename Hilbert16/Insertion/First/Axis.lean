module

public import Hilbert16.Insertion.UpperContact
public import Hilbert16.Insertion.WorkspaceActive
public import Hilbert16.Insertion.ProgramSigned

@[expose] public section

/-! Restore the absolute time direction on an activated workspace.
The remaining ordinary variables retain their original coordinates. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) {α : Type} {D : System α}
    (W : Workspace C.lower D) (c : W.slots.V × W.P) (σ : ℕ → ℕ)
    (hs : StrictMono σ) (x : ℕ → (C.upper W).Inputs)

abbrev Start := (C.upper W).Active c σ hs x

namespace Start
variable {C W c σ hs x} (P : C.Start W c σ hs x)

abbrev top := Vertex.of P.good
abbrev read := P.free.prodCongr P.ordinary
abbrev map : P.top.points →L[ℝ] X.points := (C.upper W).original.comp P.read.toContinuousLinearMap
abbrev field := F ∘ P.map
abbrev axis : P.box.Axis :=
  ⟨W.Ord,(C.axisEquiv W).toContinuousLinearEquiv.trans P.ordinary.symm,P.ordinary.symm (A.origin,0)⟩
abbrev lower := P.free.prodCongr (ContinuousLinearEquiv.refl ℝ W.Ord)
abbrev old := W.original.comp P.lower.toContinuousLinearMap

theorem signed (w : K.WidthRules) (a : K.Parameters) (J : HitFloor)
    (hv : ∀ u ∈ W.widths, (J.pull hs.tendsto_atTop).Visible (u ∘ (C.upper W).physical ∘ x)) :
    P.field ∈ K.algebra P.top.chart :=
  (P.program J {F} hv).pull w a _ C.field

theorem centre : P.ordinary P.box.b = (X.box.b,c) :=
  tendsto_nhds_unique ((P.ordinary.continuous.tendsto _).comp P.box.hy)
    ((tendsto_snd.comp P.goes).comp P.box.hits)

theorem coords (y) : P.axis.coords y =
    (((A.coords (P.ordinary y).1).1,(P.ordinary y).2),(A.coords (P.ordinary y).1).2) := by
  change (C.axisEquiv W).symm (P.ordinary (y-P.ordinary.symm (A.origin,0))) = _
  rw [map_sub,P.ordinary.apply_symm_apply]
  exact Prod.ext (Prod.ext rfl (sub_zero _)) rfl

theorem time : P.axis.t = A.t := by
  unfold Axis.t
  rw [P.coords,P.centre]

theorem base : P.axis.b = (A.b,c) := by
  unfold Axis.b
  rw [P.coords,P.centre]

theorem put (q) : P.read (P.axis.put q) = C.raise W (P.lower q.1,q.2) := by
  refine Prod.ext rfl ?_
  change P.ordinary (P.ordinary.symm (A.origin,0) + P.ordinary.symm (C.axisEquiv W (q.1.2,q.2))) = _
  rw [map_add,P.ordinary.apply_symm_apply,P.ordinary.apply_symm_apply]
  exact Prod.ext rfl (zero_add _)

theorem recover (q) : P.map (P.axis.put q) = A.put (P.old q.1,q.2) := by
  change (C.upper W).original (P.read (P.axis.put q)) = _
  rw [P.put,C.raise_original]
  rfl

theorem inner : Tendsto P.lower P.axis.rest.ranges (W.ranges c) := by
  have hv : Tendsto P.free P.box.free (C.upper W).free :=
    (tendsto_fst.comp P.goes).comp (tendsto_id.prodMk tendsto_const_nhds)
  rw [C.upper_free] at hv
  change Tendsto P.lower (P.box.free ×ˢ 𝓝 P.axis.b) (W.free ×ˢ 𝓝 (A.b,c))
  rw [P.base]
  exact (hv.comp tendsto_fst).prodMk tendsto_snd

end Start
end Hilbert16.Insertion.Vertex.Centre

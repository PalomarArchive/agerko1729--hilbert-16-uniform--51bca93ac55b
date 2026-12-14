module

public import Hilbert16.Insertion.First.Cases
public import Hilbert16.Insertion.First.Rates
public import Hilbert16.Insertion.JetTest.Argument

@[expose] public section

/-! In the bounded case the transverse parameter is an
ordinary axis along which every unsolved input is fixed. -/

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

variable {b : Exponent (D.n+1)} (h : S.Bounded b)

abbrev transverse : S.Y.box.Axis :=
  ⟨W.Ord,(S.ordinary.trans ((ContinuousLinearEquiv.refl ℝ W.Ord).prodCongr
    (LinearEquiv.ofBijective S.coord.toLinearMap h.2.2.1).toContinuousLinearEquiv)).symm,0⟩

theorem transverse_coords (y) : (S.transverse h).coords y = ((S.ordinary y).1,S.coord (S.ordinary y).2) := by
  unfold Axis.coords
  change (S.transverse h).e.symm (y - 0) = _
  rw [sub_zero]
  rfl

theorem transverse_ratio : S.ratio = JetTest.coord (S.transverse h) ∘ Prod.snd := by
  funext z
  change S.shift + S.coord (S.ordinary z.2).2 = ((S.transverse h).coords z.2).2
  rw [S.transverse_coords,h.2.1,zero_add]

theorem transverse_height : JetTest.Transverse (S.transverse h) (S.height / S.width) := by
  have he := S.ratio_eq
  rw [S.transverse_ratio h] at he
  exact S.Y.box.hits.eventually (eventually_bind.mp he)

theorem rest_dir : S.rest (0,(S.transverse h).dir) = 0 := by
  rw [S.rest_eq]
  refine Prod.ext (map_zero S.free) ?_
  have ht := congrArg Prod.fst (S.transverse_coords h ((S.transverse h).e (0,1)))
  change ((S.transverse h).e.symm ((S.transverse h).e (0,1)-0)).1 = _ at ht
  rw [sub_zero,(S.transverse h).e.symm_apply_apply] at ht
  exact ht.symm

theorem escape_height (hs : S.Escape) : JetTest.Germ S.Y.box (S.height / S.width) (fun _ => S.shift) := by
  have he := S.ratio_eq
  rw [S.const_ratio hs] at he
  exact S.Y.box.hits.eventually (eventually_bind.mp he)
end Return

end Start
end Hilbert16.Insertion.Vertex.Centre

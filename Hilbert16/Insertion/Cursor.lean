module

public import Hilbert16.Insertion.StackExtra

@[expose] public section

/-! Coordinates for replaying a sequence of scalar solves above an enlarged
working space. The extra ordinary inputs remain unchanged. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]

variable {K : GraphRules} {B : Vertex K} {α : Type} {D : System α} (W : Workspace B D)
variable (Y : Vertex K)
namespace Workspace

structure Setup where
  Extra : Type
  [grp : NormedAddCommGroup Extra]
  [sp : NormedSpace ℝ Extra]
  [fin : FiniteDimensional ℝ Extra]
  free : Y.box.X →L[ℝ] X D.f
  ordinary : Y.box.Y ≃L[ℝ] W.Ord × Extra

attribute [instance] Setup.grp Setup.sp Setup.fin

namespace Setup
variable {W Y} (M : W.Setup Y)

def project := M.free.prodMap ((ContinuousLinearMap.fst ℝ _ _).comp M.ordinary.toContinuousLinearMap)
def extra (z : Y.points) := (M.ordinary z.2).2

structure Cursor (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  Z : Vertex K
  first : Z.box.X ≃L[ℝ] Y.box.X
  ordinary : Z.box.Y ≃L[ℝ] V × M.Extra
  forward : Z.points → Y.points
  linear : ∀ z, (forward z).1 = first z.1
  extra : ∀ z, M.extra (forward z) = (ordinary z.2).2
  recover : Y.points →L[ℝ] Z.points
  offset : Z.points
  identity : ∀ z, recover (forward z) + offset = z

def initial (e : V ≃L[ℝ] W.Ord) : M.Cursor V where
  Z := Y
  first := .refl ℝ _
  ordinary := M.ordinary.trans (e.symm.prodCongr (.refl ℝ _))
  forward := id
  linear _ := rfl
  extra _ := rfl
  recover := .id ℝ _
  offset := 0
  identity _ := add_zero _

namespace Cursor
variable {M} (Q : M.Cursor V) (p : X D.f × V → W.Ord) (x : ℕ → X D.f × V) (ξ : ℕ → Y.points)

def param := (M.free.comp Q.first.toContinuousLinearMap).prodMap
  ((ContinuousLinearMap.fst ℝ _ _).comp Q.ordinary.toContinuousLinearMap)

def ref (z : Q.Z.points) : Y.points :=
  (Q.first z.1,M.ordinary.symm (p (Q.param z),(Q.ordinary z.2).2))

def shadow (i : ℕ) : Q.Z.points :=
  (Q.first.symm (ξ i).1,Q.ordinary.symm ((x i).2,M.extra (ξ i)))

theorem proj_ref : M.project ∘ Q.ref p = W.trace p ∘ Q.param :=
  funext fun _ => Prod.ext rfl (congrArg Prod.fst (M.ordinary.apply_symm_apply _))

theorem matching (h : M.project ∘ ξ =ᶠ[atTop] W.trace p ∘ x) :
    Q.param ∘ Q.shadow x ξ =ᶠ[atTop] x := by
  filter_upwards [h] with i hi
  exact Prod.ext ((congrArg M.free (Q.first.apply_symm_apply _)).trans (congrArg Prod.fst hi))
    (congrArg Prod.fst (Q.ordinary.apply_symm_apply _))

theorem aligned (h : M.project ∘ ξ =ᶠ[atTop] W.trace p ∘ x) :
    Q.ref p ∘ Q.shadow x ξ =ᶠ[atTop] ξ := by
  filter_upwards [h,Q.matching p x ξ h] with i hi hh
  refine Prod.ext (Q.first.apply_symm_apply _) ?_
  apply M.ordinary.injective
  rw [show ((Q.ref p ∘ Q.shadow x ξ) i).2 = M.ordinary.symm _ from rfl,M.ordinary.apply_symm_apply]
  exact Prod.ext ((congrArg p hh).trans (congrArg Prod.snd hi.symm))
    (congrArg (fun u : V × M.Extra => u.2) (Q.ordinary.apply_symm_apply ((x i).2,M.extra (ξ i))))

end Cursor
end Setup
end Workspace

end Hilbert16.Insertion

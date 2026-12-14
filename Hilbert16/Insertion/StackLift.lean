module

public import Hilbert16.Insertion.Stack

@[expose] public section

/-! Lifting the parameter space of a regular scalar solve before
adjoining further independent bounded inputs. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {V T H : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

namespace Split
variable (A : Split V T) (H)

def extend : Split (V × H) (T × H) where
  e := LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => (A.e (z.1.1,z.2),z.1.2)
      invFun := fun z => (((A.e.symm z.1).1,z.2),(A.e.symm z.1).2)
      left_inv := by intro z; simp
      right_inv := by intro z; simp
      map_add' := fun z q => Prod.ext (A.e.map_add (z.1.1,z.2) (q.1.1,q.2)) rfl
      map_smul' := fun r z => Prod.ext (A.e.map_smul r (z.1.1,z.2)) rfl }
  origin := (A.origin,0)

theorem extend_read (z : T × H) (t : ℝ) : (A.extend H).read (z,t) = (A.read (z.1,t),z.2) :=
  Prod.ext rfl (zero_add _)

end Split

variable {K : GraphRules} {B : Vertex K} {α : Type} {D : System α} (W : Workspace B D)
variable {β : Type} {D' : System β} (Z : Workspace B D')

namespace Workspace
structure Extra (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H] where
  pref : W.Prefix Z
  block : Z.Ord ≃L[ℝ] (W.Ord × H)
  first : ∀ z, (block z).1 = pref.ordinary z

variable {W Z}
namespace Extra
variable (M : W.Extra Z H) (V)
def prev : X D'.f × (V × H) →L[ℝ] X D.f × V := M.pref.ambient.first.prodMap (ContinuousLinearMap.fst ℝ _ _)

variable {V}
def push (p : X D.f × V → W.Ord) (w : X D'.f × (V × H)) := M.block.symm (p (M.prev V w),w.2.2)

omit [FiniteDimensional ℝ H] in
theorem square (p : X D.f × V → W.Ord) (w) : M.pref.drop (Z.trace (M.push p) w) = W.trace p (M.prev V w) := by
  have hu := congrArg Prod.fst (M.pref.old (Z.trace (M.push p) w))
  refine Prod.ext hu ?_
  rw [M.pref.state,← M.first]
  exact congrArg Prod.fst (M.block.apply_symm_apply _)

theorem commute (A : Split V T) (s : X D.f × T → ℝ) :
    M.prev V ∘ (A.extend H).plan (s ∘ M.prev T) = A.plan s ∘ M.prev T := rfl

theorem turn (A : Split V T) : M.prev V (0,(A.extend H).dir) = (0,A.dir) := Prod.ext (map_zero M.pref.ambient.first) rfl

theorem plans (A : Split V T) (p : X D.f × V → W.Ord) (s : X D.f × T → ℝ) :
    M.push (p ∘ A.plan s) = M.push p ∘ (A.extend H).plan (s ∘ M.prev T) := by
  funext w
  change M.block.symm (_,_) = M.block.symm (_,0 + w.2.2)
  rw [zero_add]; rfl

end Extra

omit [FiniteDimensional ℝ H] in
theorem Prefix.factor (P : W.Prefix Z) {a} (ha : 0 ≤ a) :
    ∃ b, 0 ≤ b ∧ W.factor a ∘ P.drop = Z.factor b := by
  obtain ⟨b,hb,he⟩ := P.ambient.nonneg_mono ha
  exact ⟨b,hb,funext fun z => (congrArg _ (P.old z)).trans (congrFun he (Z.physical z))⟩
end Workspace

end Hilbert16.Insertion

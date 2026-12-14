module

public import Hilbert16.Insertion.Total

@[expose] public section

/-! The additional bounded coordinates of an insertion. -/

noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Insertion
open Flags
namespace Addition
variable {α : Type} {f : Frame α} {g : Frame (α × ℝ)} (h : Addition f g)

def extra (_h : Addition f g) := g.ordinary \ (product f).ordinary

abbrev Extra := ↥h.extra → ℝ

def more (i : ↥h.extra) : ↥g.ordinary := ⟨i.val,(Finset.mem_sdiff.mp i.2).1⟩

def take : Y g →L[ℝ] h.Extra := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (h.more i)

def fill : Y f × h.Extra →L[ℝ] Y g := ContinuousLinearMap.pi fun i =>
  if hi : i.val ∈ (product f).ordinary then
    (ContinuousLinearMap.proj (⟨(Finset.mem_map.mp hi).choose,
      (Finset.mem_map.mp hi).choose_spec.1⟩ : ↥f.ordinary)).comp (ContinuousLinearMap.fst _ _ _)
  else
    (ContinuousLinearMap.proj (⟨i.val,Finset.mem_sdiff.mpr ⟨i.2,hi⟩⟩ : ↥h.extra)).comp
      (ContinuousLinearMap.snd _ _ _)

theorem project_fill (y : Y f) (u : h.Extra) : h.second (h.fill (y,u)) = y := by
  funext i
  have hi : (h.oldY i).val ∈ (product f).ordinary := Finset.mem_map.mpr ⟨_,i.2,rfl⟩
  change h.fill (y,u) (h.oldY i) = _
  simp only [fill,ContinuousLinearMap.pi_apply,dite_eq_left hi]
  exact congrArg y (Subtype.ext (lift.injective (Finset.mem_map.mp hi).choose_spec.2))

theorem take_fill (y : Y f) (u : h.Extra) : h.take (h.fill (y,u)) = u := by
  funext i
  have hi : (h.more i).val ∉ (product f).ordinary := (Finset.mem_sdiff.mp i.2).2
  change h.fill (y,u) (h.more i) = _
  simp only [fill,ContinuousLinearMap.pi_apply,dite_eq_right hi]
  rfl

theorem fill_take (z : Y g) : h.fill (h.second z,h.take z) = z := by
  funext i
  by_cases hi : i.val ∈ (product f).ordinary
  · obtain ⟨j,hj,he⟩ := Finset.mem_map.mp hi
    have he' : h.oldY ⟨j,hj⟩ = i := Subtype.ext he
    rw [← he']
    exact congrFun (h.project_fill _ _) ⟨j,hj⟩
  exact congrFun (h.take_fill _ _) ⟨i.val,Finset.mem_sdiff.mpr ⟨i.2,hi⟩⟩

end Addition

theorem Extension.dim_extra {α : Type} {D : System α} {w} (T : Extension D w) :
    Module.finrank ℝ T.add.Extra ≤ 1 := by
  have he : Injective T.add.fill := by
    rintro ⟨x,u⟩ ⟨y,v⟩ hh
    exact Prod.ext (by simpa only [T.add.project_fill] using congrArg T.add.second hh)
      (by simpa only [T.add.take_fill] using congrArg T.add.take hh)
  have h := (LinearMap.finrank_le_finrank_of_injective (f := T.add.fill.toLinearMap) he).trans T.count
  rw [Module.finrank_prod] at h
  exact Nat.le_of_add_le_add_left h

end Hilbert16.Insertion

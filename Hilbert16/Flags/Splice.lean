module

public import Hilbert16.Flags.SideFit
public import Hilbert16.Flags.TreeAverage
public import Hilbert16.Transfer.Tree.Sign

@[expose] public section

/-! Splicing two lateral coefficient trees below the leading band. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Transfer.Tree
variable {n q : ℕ} {Y : Type}

def switchRow (f g : Point n Y → ℂ) (x : Point n Y) := if sign x then f x else g x

def splice : {q : ℕ} → Tree n Y q → Tree n Y q → Tree n Y q
  | 0,D,E => .pair (fun σ => if σ then D.values true else E.values false)
  | _+1,D,E => .step (switchRow D.root E.root) (D.support.union E.support)
    (fun t => splice (D.next t) (E.next t))

@[simp] lemma splice_root (D E : Tree n Y q) : (D.splice E).root = switchRow D.root E.root := by
  cases q with
  | zero =>
    cases D; cases E
    funext x
    simp only [splice,values,root,switchRow]
    cases sign x <;> rfl
  | succ q => rfl

@[simp] lemma splice_next (D E : Tree n Y (q+1)) (t : ℝ) : (D.splice E).next t = (D.next t).splice (E.next t) := rfl

lemma splice_sideArray (D E : Tree n Y q) (σ : Bool) (w : List ℝ) :
    (D.splice E).sideArray σ w = if σ then D.sideArray true w else E.sideArray false w := by
  induction q generalizing w with
  | zero => cases D; cases E; cases w <;> cases σ <;> rfl
  | succ q ih =>
    cases w with
    | nil => cases D; cases E; cases σ <;> rfl
    | cons t w => rw [sideArray_next,splice_next,ih,sideArray_next,sideArray_next]

@[simp] lemma splice_center (D E : Tree n Y q) : (D.splice E).centerValue = D.centerValue := by
  rw [center_array,center_array]
  exact splice_sideArray D E true _

@[simp] lemma splice_zero : (0 : Tree n Y q).splice 0 = 0 := by
  induction q with
  | zero => unfold splice; congr 1; funext σ; cases σ <;> rfl
  | succ q ih =>
    rw [splice,zero_step]
    simp only [support,Support.union_zero,next,ih]
    congr 1
    funext x
    simp [switchRow,root]

variable {D E : Tree n Y q}

lemma Clean.splice (hd : D.Clean) (he : E.Clean) (h : D.centerValue = E.centerValue) :
    (D.splice E).Clean := by
  induction q with
  | zero => exact he.trans h.symm
  | succ q ih =>
    exact ⟨fun _ h => h.elim (fun h => hd.1 h) (fun h => he.1 h),ih hd.2 he.2 h⟩

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J : Set Y}

theorem Legal.splice (hd : D.Legal J) (he : E.Legal J) : (D.splice E).Legal J := by
  induction q with
  | zero =>
    cases D; cases E
    intro σ
    cases σ
    · exact he false
    exact hd true
  | succ q ih =>
    refine ⟨fun t ht => ?_,fun t => ih (hd.unroll.2 _) (he.unroll.2 _)⟩
    change (D.next t).splice (E.next t) = 0
    rw [hd.unroll.1 _ (fun h => ht (.inl h)),he.unroll.1 _ (fun h => ht (.inr h)),splice_zero]

end Hilbert16.Transfer.Tree

namespace Hilbert16.Flags.Layout
open Transfer Tree
variable {n q : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J : Set Y}
  {D E : Tree n Y (q+1)}

lemma sideTail_splice (hd : D.Legal J) (he : E.Legal J) (i : Fin (n+1)) (r : ℝ) :
    sideTail i (D.splice E) r = switchRow (sideTail i D r) (sideTail i E r) := by
  let I := (D.splice E).support
  have hx (F : Tree n Y (q+1)) (hf : F.Legal J) (hs : F.support.set ⊆ I.set) :
      sideTail i F r = F.root - ∑ t ∈ I.cut r,sidePiece i F t := by
    unfold sideTail
    congr 1
    refine Finset.sum_subset (fun _ ht => Support.mem_cut.mpr ⟨hs (Support.mem_cut.mp ht).1,(Support.mem_cut.mp ht).2⟩)
      (fun t ht hn => ?_)
    have hh : t ∉ F.support.set := fun h => hn (Support.mem_cut.mpr ⟨h,(Support.mem_cut.mp ht).2⟩)
    simp [sidePiece,hf.unroll.1 _ hh]
  rw [hx D hd subset_union_left,hx E he subset_union_right]
  funext x
  simp only [sideTail,Pi.sub_apply,Finset.sum_apply,sidePiece,Pi.mul_apply,splice_next,splice_root,switchRow]
  cases sign x <;> rfl

end Hilbert16.Flags.Layout


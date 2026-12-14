module

public import Hilbert16.Flags.NearTree

@[expose] public section

/-! Delete negative parents along the zero branch of a
signed expansion. Actual values and the center are unchanged. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Transfer
open Flags Flags.Layout

def Support.upper (S : Support) : Support := ⟨S.set ∩ Ici 0,S.finite.mono inter_subset_left⟩

lemma Support.upper_cut (S : Support) (d : ℝ) : S.upper.cut d = (S.cut d).filter (fun t => 0 ≤ t) := by
  ext t; simp [upper,and_assoc,and_comm]

namespace Tree
variable {Y : Type} {n q : ℕ} {D : Tree n Y q} {J : Set Y}

def trim : {q : ℕ} → Tree n Y q → Tree n Y q
  | 0,D => D
  | _+1,D => .step D.root D.support.upper
      (fun t => if t < 0 then 0 else if t = 0 then trim (D.next 0) else D.next t)

@[simp] lemma trim_root (D : Tree n Y q) : D.trim.root = D.root := by cases q <;> rfl

@[simp] lemma trim_center (D : Tree n Y (q+1)) : D.trim.next 0 = (D.next 0).trim := by simp [trim,next]

lemma trim_next_neg (D : Tree n Y (q+1)) {t : ℝ} (ht : t < 0) : D.trim.next t = 0 := by simp [trim,next,ht]

lemma trim_next_pos (D : Tree n Y (q+1)) {t : ℝ} (ht : 0 < t) : D.trim.next t = D.next t := by
  simp [trim,next,ht.not_gt,ht.ne']

@[simp] lemma trim_zero : (0 : Tree n Y q).trim = 0 := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [trim,zero_step]
    congr 1
    · ext t; simp [support,Support.upper]
    funext t
    simp [next,ih]

@[simp] lemma trim_centerValue (D : Tree n Y q) : D.trim.centerValue = D.centerValue := by
  induction q with
  | zero => rfl
  | succ q ih => rw [centerValue,trim_center,ih]; rfl

theorem Cleared.trim_array (hv : D.Cleared J 0) (w : List ℝ) : EqOn (D.trim.array w) (D.array w) J := by
  induction q generalizing w with
  | zero => exact fun _ _ => rfl
  | succ q ih =>
    cases w with
    | nil => rw [array_wrong (by simp),array_wrong (by simp)]; exact fun _ _ => rfl
    | cons t w =>
      rw [array_next,array_next]
      rcases lt_trichotomy t 0 with ht|rfl|ht
      · rw [trim_next_neg _ ht,zero_array]
        exact fun _ h => (hv.below ht w _ h true).symm
      · rw [trim_center]; exact ih hv.next w
      rw [trim_next_pos _ ht]; exact fun _ _ => rfl

theorem Legal.trim [NormedAddCommGroup Y] [NormedSpace ℂ Y] (hd : D.Legal J) : D.trim.Legal J := by
  induction q with
  | zero => exact hd
  | succ q ih =>
    refine ⟨fun t ht => ?_,fun t => ?_⟩
    · change D.trim.next _ = 0
      by_cases h : t < 0
      · exact trim_next_neg _ h
      have he := hd.unroll.1 t (fun he => ht ⟨he,le_of_not_gt h⟩)
      rcases (le_of_not_gt h).eq_or_lt with rfl|hu
      · rw [trim_center,he,trim_zero]
      rw [trim_next_pos _ hu,he]
    change (D.trim.next t).Legal J
    rcases lt_trichotomy t 0 with ht|rfl|ht
    · rw [trim_next_neg _ ht]; exact legal_zero J
    · rw [trim_center]; exact ih (hd.unroll.2 0)
    rw [trim_next_pos _ ht]; exact hd.unroll.2 _

end Tree
end Hilbert16.Transfer

namespace Hilbert16.Flags.Layout
open Transfer
variable {Y : Type} {n q : ℕ} (D : Tree n Y (q+1)) (i : Fin (n+1))

lemma sideTail_trim (d : ℝ) :
    sideTail i D.trim d = sideTail i D d + ∑ t ∈ (D.support.cut d).filter (fun t => t < 0), sidePiece i D t := by
  unfold sideTail
  rw [Tree.trim_root,show D.trim.support = D.support.upper from rfl,Support.upper_cut]
  have he : (∑ t ∈ (D.support.cut d).filter (fun t => 0 ≤ t), sidePiece i D.trim t) =
      ∑ t ∈ (D.support.cut d).filter (fun t => 0 ≤ t), sidePiece i D t := by
    refine Finset.sum_congr rfl fun t ht => ?_
    unfold sidePiece
    rcases (Finset.mem_filter.mp ht).2.eq_or_lt with rfl | hp
    · rw [Tree.trim_center,Tree.trim_root]
    rw [Tree.trim_next_pos _ hp]
  rw [he,← Finset.sum_filter_add_sum_filter_not (D.support.cut d) (fun t => 0 ≤ t)]
  simp only [not_le,sub_add_eq_sub_sub,sub_add_cancel]

end Hilbert16.Flags.Layout

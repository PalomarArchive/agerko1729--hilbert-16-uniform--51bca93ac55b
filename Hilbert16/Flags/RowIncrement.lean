module

public import Hilbert16.Flags.RowFit

@[expose] public section

/-! Splitting off the actual zero child in a transition. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Transfer
open Flags

def Support.origin : Support := ⟨{0},LeftFinite.of_finite (finite_singleton _)⟩
def Support.erase (S : Support) : Support := ⟨S.set \ {0},S.finite.mono sdiff_subset⟩

theorem Support.cut_erase (S : Support) (d : ℝ) : S.erase.cut d = (S.cut d).erase 0 := by
  ext t
  simp [erase,and_comm,and_assoc]

namespace Tree
variable {n q : ℕ} {Y : Type}

def lift (D : Tree n Y q) : Tree n Y (q+1) := .step D.root .origin fun t => if t=0 then D else 0

def increment (D : Tree n Y (q+1)) : Tree n Y (q+1) :=
  .step (D.root - (D.next 0).root) D.support.erase fun t => if t=0 then 0 else D.next t

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J : Set Y}

theorem Legal.lift {D : Tree n Y q} (h : D.Legal J) : D.lift.Legal J := by
  refine ⟨fun t ht => ite_eq_right ht,fun t => ?_⟩
  dsimp only
  split <;> first | exact h | exact legal_zero J

theorem Legal.increment {D : Tree n Y (q+1)} (h : D.Legal J) : D.increment.Legal J := by
  refine ⟨fun t ht => ?_,fun t => ?_⟩
  all_goals dsimp only
  · split
    · rfl
    rename_i hn
    exact h.unroll.1 _ (fun he => ht ⟨he,hn⟩)
  split <;> first | exact legal_zero J | exact h.unroll.2 t

end Tree
end Hilbert16.Transfer

namespace Hilbert16.Flags.Layout.Moving
open Transfer
variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {Y : Type} {ord : β × ℂ → Y} {h : q+1 ≤ n+1} {D : Tree n Y (q+1)}
  {i : Fin (n+1)}

theorem partial_lift (H : Tree n Y q) (d : ℝ) :
    T.partialSum ord i (H.lift.support.cut d) H.lift.next = if 0 ≤ d then T.eval ord H.root else 0 := by
  change T.partialSum ord i (Support.origin.cut d) _ = _
  by_cases hd : 0 ≤ d
  · have he : Support.origin.cut d = {0} := by ext t; simp [Support.origin]; rintro rfl; exact hd
    rw [he,ite_eq_left hd]
    simp [partialSum,Tree.lift,Tree.next,Expansion.weight,funext_iff]
  have he : Support.origin.cut d = ∅ := by ext t; simp [Support.origin]; rintro rfl; exact lt_of_not_ge hd
  simp [partialSum,he,hd]

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J K : Set Y}

theorem partial_increment (hl : D.Legal J) (d : ℝ) :
    T.partialSum ord i (D.increment.support.cut d) D.increment.next =
    T.partialSum ord i (D.support.cut d) D.next -
      T.partialSum ord i ((D.next 0).lift.support.cut d) (D.next 0).lift.next := by
  rw [partial_lift]
  have he : T.partialSum ord i (D.increment.support.cut d) D.increment.next =
      T.partialSum ord i ((D.support.cut d).erase 0) D.next := by
    change T.partialSum _ _ (D.support.erase.cut d) _ = _
    rw [Support.cut_erase]
    refine Finset.sum_congr rfl fun t ht => ?_
    simp only [Tree.increment,Tree.next,ite_eq_right (Finset.mem_erase.mp ht).1]
  rw [he]
  by_cases hd : 0 ∈ D.support.cut d
  · rw [ite_eq_left (Support.mem_cut.mp hd).2,eq_sub_iff_add_eq]
    have hh := Finset.sum_erase_add _ (T.piece ord i D) hd
    have hz : T.piece ord i D 0 = T.eval ord (D.next 0).root := by
      ext x; simp [piece,Expansion.weight]
    rwa [hz] at hh
  rw [Finset.erase_eq_of_notMem hd]
  by_cases ha : 0 ≤ d
  · have hz := hl.unroll.1 0 (fun hx => hd (Support.mem_cut.mpr ⟨hx,ha⟩))
    simp [hz]
  simp [ha]

variable [m.NeBot] {T}

theorem Rows.lift {H : Tree n Y q} (hl : H.Legal J) (hh : T.Fits ord H ((Nat.le_succ _).trans h))
    (hk : K ⊆ J) (ho : T.OnBand ord K 0) : T.Rows J ord H.lift h where
  legal := hl.lift
  child t := by
    change T.Fits ord (if t=0 then H else 0) _
    split <;> first | exact hh | exact T.fits_zero _ _
  cut d ε hε := by
    rw [partial_lift]
    change Expansion.Estimate _ _ (T.eval ord H.root - _) _
    split
    · rw [sub_self]; exact ⟨0,.of_forall fun _ => by simp [Real.exp_nonneg]⟩
    rename_i hd
    rw [sub_zero]
    exact Expansion.Estimate.of_subexponential (T.child_subexp hh hl hk ho hε) (lt_of_not_ge hd)

theorem Rows.increment (hd : T.Rows J ord D h) (hk : K ⊆ J) (ho : T.OnBand ord K 0) :
    T.Rows J ord D.increment h where
  legal := hd.legal.increment
  child t := by
    change T.Fits ord (if t=0 then 0 else D.next t) _
    split <;> first | exact hd.child _ | exact T.fits_zero _ _
  cut d ε he := by
    rw [partial_increment T hd.legal]
    have hh := (hd.cut d ε he).sub ((Rows.lift (hd.legal.unroll.2 0) (hd.child 0) hk ho).cut d ε he)
    rw [sub_sub_sub_comm] at hh
    exact hh

end Hilbert16.Flags.Layout.Moving

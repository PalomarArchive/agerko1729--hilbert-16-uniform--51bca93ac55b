module

public import Hilbert16.Flags.WholeRecovery

@[expose] public section

/-! Exact finite-cutoff identities on the side of a zone. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Transfer Generated
variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {Y : Type} {ord : β × ℂ → Y} {D E : Tree n Y (q+1)} (hq : q+1 ≤ n+1) (c : ℝ)

lemma sideError_atom (e : Exponent (q+1)) (g : Y → ℂ) :
    T.sideError ord (Tree.atom hq e g) hq c =
      if Exponent.head e ≤ c then 0 else T.eval ord (Tree.atom hq e g).root := by
  let D := Tree.atom hq e g
  have he : D.support.set = {Exponent.head e} := by
    change range (fun _ : Unit => Exponent.head e) = _
    exact range_const
  change T.eval ord D.root - T.partialSum ord (top hq) (D.support.cut c) D.next = _
  split
  · rename_i hc
    have hu : D.support.cut c = {Exponent.head e} := by
      ext t; simp only [Support.mem_cut,he,mem_singleton_iff,Finset.mem_singleton]
      exact ⟨And.left,fun h => ⟨h,h.trans_le hc⟩⟩
    rw [hu,partialSum,Finset.sum_singleton,sub_eq_zero]
    dsimp only [D]
    rw [Tree.atom_next,ite_eq_left rfl,T.atom_eval,T.atom_eval,split_character _ e,
      T.first_character,remaining_character,T.stack_tail,mul_assoc]
  rename_i hc
  have hu : D.support.cut c = ∅ := by
    ext t; simp [Support.mem_cut,he]; rintro rfl; exact lt_of_not_ge hc
  rw [hu,partialSum,Finset.sum_empty,sub_zero]

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J : Set Y}

lemma sideError_sum {I : Type*} (s : Finset I) {D : I → Tree n Y (q+1)} (h : ∀ i ∈ s, (D i).Legal J) :
    T.sideError ord (Tree.sum s D) hq c = ∑ i ∈ s, T.sideError ord (D i) hq c := by
  unfold sideError
  rw [Tree.sum_root,T.eval_sum,Finset.sum_sub_distrib]
  congr 1
  exact T.partialSum_collect s (D := D) (S := Support.unions s fun i => (D i).support)
    (H := fun t => Tree.sum s fun i => (D i).next t)
    (fun i hi => Support.cut_subset s (fun i => (D i).support) hi c)
    (fun i hi => (h i hi).unroll.1) (fun _ _ => Tree.sum_root _ _)

lemma sideError_plus (h : D.Legal J) (k : E.Legal J) :
    T.sideError ord (D.plus E) hq c = T.sideError ord D hq c + T.sideError ord E hq c := by
  unfold Tree.plus
  rw [T.sideError_sum hq c _ (J := J) (by intro i _; cases i <;> assumption)]
  simp

lemma sideError_clear (h : D.Legal J) :
    T.sideError ord (D.eraseAt hq 0) hq 0 = T.sideError ord D hq 0 := by
  rw [Tree.eraseAt,T.sideError_plus _ _ h (Tree.legal_atom _ _ (fun _ he => (h.analytic_array _ _ he).neg)),
    T.sideError_atom,ite_eq_left (show Exponent.head 0 ≤ 0 from le_rfl),add_zero]

end Hilbert16.Flags.Layout.Moving

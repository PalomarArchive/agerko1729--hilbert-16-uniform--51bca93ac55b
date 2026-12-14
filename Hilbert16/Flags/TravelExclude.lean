module

public import Hilbert16.Flags.TravelNegative

@[expose] public section

/-! The bound on the number of shifts used to remove all negative
exponents depends only on the zero branch of the tree. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Gluing Transfer
variable {α : Type*} {β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k d : ℕ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
  {q : ℕ} {Y : Type} {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
  (W : Fin (n+1) → β × ℂ → ℂ) (X : ℕ → β × ℂ → Point n Y)
  {V : Point n Y → ℂ} {S : Support} {H : ℝ → Tree n Y q} {D : Tree n Y q} {hq : q+1 ≤ n+1}


variable {T W X} [m.NeBot] [NormedAddCommGroup Y] [NormedSpace ℂ Y]

theorem Reads.exclude {D : Tree n Y (q+1)}
    (hm : Reads X R w D) (hl : D.Legal J) (hf : T.Travel W X D hq) (hc : D.Cleared J 0)
    (hk : K ⊆ J) (ho : T.Endpoints X K) (hg : T.Passable R (top hq) k w G) (he : T.Selections W R) (hw : T.Weights W) (hW : T.SidePhase W) :
    T.Excluded W X (k+D.trimCost) D hq := by
  induction q using Nat.strong_induction_on generalizing k G w with
  | h q ih =>
    cases D with
    | step V S H =>
      let i := top hq
      let I := Tree.budget S 0
      let a := k+3*I.card+3
      let b := k+(Tree.step V S H).trimCost
      have hb : b = a+(H 0).trimCost := by 
        change k+(3*I.card+3+(H 0).trimCost) = (k+3*I.card+3)+(H 0).trimCost
        omega
      have ha : a ≤ b := by omega
      have ht := hm.cut hl hf hk ho hW.similar (t := 0) (fun _ ht => hc.below ht)
      refine ⟨fun t hs hu r => ?_,?_⟩
      · have hj : t ∈ I := Finset.mem_insert_of_mem (Support.mem_cut.mpr ⟨hs,hu.le.trans (by norm_num)⟩)
        obtain ⟨C,hC⟩ := hm.excluded_term ho hk hg he hw hW ht hj hu (hc.below hu) r
        exact ⟨C,hC.filter_mono (T.flank_later _ ha)⟩
      cases q with
      | zero => trivial
      | succ q =>
        have hi : top hq ≠ 0 := by intro e; have h := congrArg Fin.val e; simp [top] at h
        obtain ⟨ε,hε⟩ := (hg.follow_weight hi ht he hw).exists
        have hu := ih q (Nat.lt_succ_self q) (hm.next 0) (hl.2 0) (hf.2.1 0) hc.next hε
        exact hu.later (show k+3*I.card+1+(H 0).trimCost ≤ b by unfold a at hb; omega)

theorem Traversal.exclude {D : Tree n Y (n+1)} (h : T.Traversal W X J D) (hp : T.SidePhase W)
    (hc : D.Cleared J 0) : T.Excluded W X D.trimCost D le_rfl := by
  obtain ⟨K,hK,ho⟩ := h.ends
  have hh := reads_journey X J D
  have hb : T.Passable (journey X J D) (Fin.last n) 0 [] (D.root ∘ X (n+1)) :=
    ⟨by simp,.of_forall fun _ => trivial,h.travel.1.whole,.of_forall fun _ _ _ _ => congrFun hh.root.symm _⟩
  have hr := hh.exclude h.legal h.travel hc hK ho hb h.selections h.weights hp
  rwa [Nat.zero_add] at hr

end Hilbert16.Flags.Layout.Moving

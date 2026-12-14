module

public import Hilbert16.Flags.NearWhole

@[expose] public section

/-! Every formally excluded parent is negligible to all
orders on the side and on sufficiently narrow collars.
The finite delay depends only on the zero-branch supports. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Transfer.Tree
variable {Y : Type} {n : ℕ}

def trimCost : {q : ℕ} → Tree n Y q → ℕ
  | 0,_ => 0
  | _+1,D => 3*(budget D.support 0).card+3+trimCost (D.next 0)
end Hilbert16.Transfer.Tree

namespace Hilbert16.Flags.Layout.Moving
open Expansion Transfer
variable {α : Type*} {β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {ord : β × ℂ → Y} {k d : ℕ} {D : Tree n Y q} {h : q ≤ n+1}

def Discarded (ord : β × ℂ → Y) (k : ℕ) : {q : ℕ} → Tree n Y q → (q ≤ n+1) → Prop
  | 0,_,_ => True
  | _+1,D,h => (∀ t ∈ D.support.set, t < 0 → ∀ r,
      Expansion.Estimate (T.flank (top h) k) (T.re (top h)) (T.piece ord (top h) D t) r ∧
      Expansion.Estimate (T.narrow (top h) k) (T.re (top h)) (T.piece ord (top h) D t) r) ∧
    Discarded ord k (D.next 0) ((Nat.le_succ _).trans h)

variable {T}
lemma Discarded.later (hd : T.Discarded ord k D h) (hk : k ≤ d) : T.Discarded ord d D h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨fun t ht hu r => ?_,ih hd.2⟩
    obtain ⟨⟨C,hC⟩,⟨K,hK⟩⟩ := hd.1 t ht hu r
    exact ⟨⟨C,hC.filter_mono (T.flank_later _ hk)⟩,K,hK.filter_mono (T.narrow_later _ hk)⟩

lemma Discarded.shift (hd : (T.delay d).Discarded ord k D h) : T.Discarded ord (d+k) D h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨fun t ht hu r => ?_,ih hd.2⟩
    have hh := hd.1 t ht hu r
    rw [T.delay_flank,T.narrow_delay] at hh
    exact hh

variable [m.NeBot] [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)}
  {w : List ℝ} {G : β × ℂ → ℂ} {hq : q+1 ≤ n+1}

theorem Match.discarded [Driven drift] {D : Tree n Y (q+1)}
    (hm : T.Match ord R w D) (hl : D.Legal J) (hf : T.NearFits ord D hq) (hc : D.Cleared J 0)
    (hk : K ⊆ J) (ho : T.OnBand ord K 0) (hg : T.Passable R (top hq) k w G) (he : T.Expands R) :
    T.Discarded ord (k+D.trimCost) D hq := by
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
      have ht := hm.near_budget hl hf hk ho (t := 0) (fun _ ht => hc.below ht)
      refine ⟨fun t hs hu r => ?_,?_⟩
      · have hu' : t ∈ S.cut 0 := Support.mem_cut.mpr ⟨hs,hu.le⟩
        have hj : t ∈ I := Finset.mem_insert_of_mem (Support.mem_cut.mpr ⟨hs,hu.le.trans (by norm_num)⟩)
        obtain ⟨C,hC⟩ := hm.negative_near hl hf hk ho hg he hc hu' hu r
        refine ⟨⟨C,hC.filter_mono (T.flank_later _ ha)⟩,?_⟩
        have hw := hg.collar_arbitrary ht he hj hu (max r t+1) ((le_max_right r t).trans_lt (lt_add_one _))
        rw [hm.child] at hw
        obtain ⟨K,hK⟩ := T.narrow_estimate ((le_max_left r t).trans_lt (lt_add_one _)) hw
        exact ⟨K,hK.filter_mono (T.narrow_later _ ha)⟩
      cases q with
      | zero => trivial
      | succ q =>
        have hi : top hq ≠ 0 := by intro e; have h := congrArg Fin.val e; simp [top] at h
        obtain ⟨ε,hε⟩ := (hg.advance_eventually hi ht he).exists
        have hu := ih q (Nat.lt_succ_self q) (hm.next 0) (hl.2 0) (hf.2.1 0) hc.next hε
        exact hu.later (show k+3*I.card+1+(H 0).trimCost ≤ b by unfold a at hb; omega)

end Hilbert16.Flags.Layout.Moving

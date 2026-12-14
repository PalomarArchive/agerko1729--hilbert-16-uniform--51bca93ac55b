module

public import Hilbert16.Flags.Spans.Edge

@[expose] public section

/-! The zero branch has a bounded extraction cost and agrees with its terminal pilot. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Gluing Transfer
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k d : ℕ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
  {q : ℕ} {Y : Type} {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
  (W : Fin (n+1) → β × ℂ → ℂ) (X : ℕ → β × ℂ → Point n Y)
  {V : Point n Y → ℂ} {S : Support} {H : ℝ → Tree n Y q} {D : Tree n Y q} {b : q ≤ n+1} {hq : q+1 ≤ n+1}

variable (R : β → TestPath.Bands (J → ℂ)) (P : β × ℂ → ℂ)

inductive ZeroLine : Fin (n+1) → List ℝ → ℕ → Prop
  | base (w : List ℝ) (I : Finset ℝ) (cut : T.Cut W R 0 w 0 I)
      (side : Decays (T.flank 0 0) (T.re 0) (raw R w-Moving.child R w 0))
      (pilot : child R w 0 =ᶠ[T.points 0 (T.zone 0)] P) : ZeroLine 0 w (3*I.card+1)
  | step (i : Fin (n+1)) (w : List ℝ) (I : Finset ℝ) (hi : i ≠ 0) (cut : T.Cut W R i w 0 I)
      (side : Decays (T.flank i 0) (T.re i) (raw R w-Moving.child R w 0))
      (d) (tail : ZeroLine (prev i) (w ++ [0]) d) : ZeroLine i w (3*I.card+1+d)

variable {T R P W X} [m.NeBot] [NormedAddCommGroup Y] [NormedSpace ℂ Y]

lemma Reads.zeroLine {D : Tree n Y (q+1)}
    (hm : Reads X R w D) (hl : D.Legal J) (hf : T.Travel W X D hq) (hc : D.Cleared J 0)
    (hs : T.CloseSides X 0 D hq) (hk : K ⊆ J) (ho : T.Endpoints X K) (hw : T.Similar W) :
    ∃ d ≤ D.trimCost,T.ZeroLine W R (fun x => D.centerValue (X 0 x).2) (top hq) w d := by
  induction q using Nat.strong_induction_on generalizing w with
  | h q ih =>
    cases D with
    | step V S H =>
      let I := Tree.budget S 0
      have ht := hm.cut hl hf hk ho hw (t := 0) (fun _ ht => hc.below ht)
      have he : Decays (T.flank (top hq) 0) (T.re (top hq)) (raw R w-Moving.child R w 0) := by
        rw [hm.root,hm.child]
        exact hs.1
      cases q with
      | zero =>
        refine ⟨3*I.card+1,?_,ZeroLine.base w I ht he ?_⟩
        · change 3*I.card+1 ≤ 3*I.card+3+(H 0).trimCost
          omega
        rw [hm.child]
        obtain ⟨_,hu⟩ := hc.next.first
        filter_upwards [ho.mem] with x hx
        change (H 0).root (X 0 x) = (H 0).centerValue (X 0 x).2
        rw [Tree.center_array]
        exact hu.terminal.1 (X 0 x) (hk hx)
      | succ q =>
        have hi : top hq ≠ 0 := by intro e; have h := congrArg Fin.val e; simp [top] at h
        obtain ⟨d,hd,hh⟩ := ih q (Nat.lt_succ_self q) (hm.next 0) (hl.2 0) (hf.2.1 0) hc.next hs.2
        refine ⟨3*I.card+1+d,?_,ZeroLine.step _ w I hi ht he d hh⟩
        change 3*I.card+1+d ≤ 3*I.card+3+(H 0).trimCost
        omega

end Hilbert16.Flags.Layout.Moving



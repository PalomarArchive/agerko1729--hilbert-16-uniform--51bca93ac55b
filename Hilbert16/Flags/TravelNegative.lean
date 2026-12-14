module

public import Hilbert16.Flags.SidePhase
public import Hilbert16.Flags.CrossTrim

@[expose] public section

/-! An excluded negative parent is negligible on the moving
flank at every order measured by the recovered phase. -/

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



def Excluded (k : ℕ) : {q : ℕ} → Tree n Y q → (q ≤ n+1) → Prop
  | 0,_,_ => True
  | q+1,D,h => (∀ t ∈ D.support.set,t < 0 → ∀ r,
      Expansion.Estimate (T.flank (top h) k) (fun x => (W (top h) x).re) (Tree.crossingTerm (X q) (W (top h)) D t) r) ∧
    Excluded k (D.next 0) ((Nat.le_succ _).trans h)

variable {T W X} {b : q ≤ n+1}

lemma Excluded.later (hd : T.Excluded W X k D b) (hk : k ≤ d) : T.Excluded W X d D b := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨fun t ht hu r => ?_,ih hd.2⟩
    obtain ⟨C,hC⟩ := hd.1 t ht hu r
    exact ⟨C,hC.filter_mono (T.flank_later _ hk)⟩

lemma Excluded.delay (hd : T.Excluded W X k D b) : (T.delay k).Excluded W X 0 D b := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨fun t ht hu r => ?_,ih hd.2⟩
    rw [T.delay_flank,add_zero]
    exact hd.1 _ ht hu _

variable [m.NeBot] [NormedAddCommGroup Y]
  (hm : Reads X R w (.step V S H)) (ho : T.Endpoints X K) (hk : K ⊆ J)
  (hg : T.Passable R (top hq) k w G) (h : T.Selections W R) (hw : T.Weights W) (hc : T.SidePhase W)
include hm ho hk hg h hw hc

theorem Reads.excluded_term (hb : T.Cut W R (top hq) w 0 I)
    (hs : t ∈ I) (ht : t < 0) (hz : (H t).Null J) (r : ℝ) :
    Expansion.Estimate (T.flank (top hq) (k+3*I.card+3)) (fun x => (W (top hq) x).re)
      (Tree.crossingTerm (X q) (W (top hq)) (.step V S H) t) r := by
  by_cases hi : top hq = 0
  · have heq : q = 0 := congrArg Fin.val hi
    subst q
    refine ⟨0,?_⟩
    have ht' := hz []
    have hq' := (T.flank_le 0 (k+3*I.card+3)).trans (T.later (Nat.zero_le _))
    filter_upwards [ho.mem.filter_mono hq'] with x hx
    have hu : (H t).root (X 0 x) = 0 := by
      cases he : H t with
      | pair F => rw [he] at ht';exact ht' _ (hk hx) (Tree.sign _)
    simp [Tree.crossingTerm,Tree.next,hu,Real.exp_nonneg]
  have hd := hg.flank_damped hb h hw hi hs ht
  rw [hm.child] at hd
  exact hc.damped hd t r


end Hilbert16.Flags.Layout.Moving

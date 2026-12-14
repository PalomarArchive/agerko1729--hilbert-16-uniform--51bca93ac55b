module

public import Hilbert16.Flags.TraversalCenter

@[expose] public section

/-! A positive surplus at the sides survives trimming of the uncharged branch. -/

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

def EdgeDecay (k : ℕ) : {q : ℕ} → Tree n Y q → (q ≤ n+1) → Prop
  | 0,_,_ => True
  | q+1,D,h => Decays (T.flank (top h) k) (fun x => (W (top h) x).re)
      (Tree.crossingError (X (q+1)) (X q) (W (top h)) D 0) ∧ EdgeDecay k (D.next 0) ((Nat.le_succ _).trans h)

def CloseSides (k : ℕ) : {q : ℕ} → Tree n Y q → (q ≤ n+1) → Prop
  | 0,_,_ => True
  | q+1,D,h => Decays (T.flank (top h) k) (T.re (top h)) (D.root ∘ X (q+1) - (D.next 0).root ∘ X q) ∧
      CloseSides k (D.next 0) ((Nat.le_succ _).trans h)

variable {T W X}

lemma EdgeDecay.later (h : T.EdgeDecay W X k D b) (hk : k ≤ d) : T.EdgeDecay W X d D b := by
  induction q with
  | zero => trivial
  | succ q ih =>
    obtain ⟨r,hr,C,hC⟩ := h.1
    exact ⟨⟨r,hr,C,hC.filter_mono (T.flank_later _ hk)⟩,ih h.2⟩

lemma CloseSides.later (h : T.CloseSides X k D b) (hk : k ≤ d) : T.CloseSides X d D b := by
  induction q with
  | zero => trivial
  | succ q ih =>
    obtain ⟨r,hr,C,hC⟩ := h.1
    exact ⟨⟨r,hr,C,hC.filter_mono (T.flank_later _ hk)⟩,ih h.2⟩

lemma SidePhase.return_decay (h : T.SidePhase W) (he : Decays (T.flank i k) (fun x => (W i x).re) F) :
    Decays (T.flank i k) (T.re i) F := by
  obtain ⟨C,hC⟩ := h i
  obtain ⟨t,ht,K,hK⟩ := he
  refine ⟨t,ht,K+t*C,?_⟩
  filter_upwards [hC.filter_mono (T.flank_later i (Nat.zero_le k)),hK] with x hx he
  have hu := (Complex.abs_re_le_norm _).trans hx
  change |T.re i x-(W i x).re| ≤ C at hu
  exact he.trans (Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left (le_of_abs_le hu) ht.le]))

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y]

theorem Excluded.closeSides (h : T.Excluded W X k D b) (hp : T.SidePhase W)
    (he : T.EdgeDecay W X k D b) (hl : D.Legal J) : T.CloseSides X k D b := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨?_, ih h.2 he.2 (hl.unroll.2 0)⟩
    let i := top b
    let I := (D.support.cut 0).filter (fun t => t < 0)
    have hh : ∀ t ∈ I,Decays (T.flank i k) (fun x => (W i x).re) (Tree.crossingTerm (X q) (W i) D t) := by
      intro t ht
      obtain ⟨ht,hu⟩ := Finset.mem_filter.mp ht
      exact ⟨1,one_pos,h.1 t (Support.mem_cut.mp ht).1 hu 1⟩
    have hz := (hp.large i k).eventually_ge_atTop 0
    have h₂ : Decays (T.flank i k) (fun x => (W i x).re)
        (Tree.crossingError (X (q+1)) (X q) (W i) D.trim 0) := by
      rw [Tree.crossingError_trim]
      exact he.1.add (Decays.sum hh hz) hz
    rw [cut_at_origin hl.trim (fun _ hx => hx.2),Tree.trim_root,Tree.trim_center,Tree.trim_root] at h₂
    exact hp.return_decay h₂

end Hilbert16.Flags.Layout.Moving

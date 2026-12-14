module

public import Hilbert16.Flags.Intrinsic.SightTuple

@[expose] public section

/-! Holomorphic composition needs compact controls only at
the central branches of each registered test. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Register
open Transfer Complexify
variable {α ι I : Type} [Fintype ι] [Fintype I] {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
  (C : L.Register bg y) (S : Set (I→ℂ)) {q : ℕ} {J : Set (ι→ℂ)} {D : I → Tree n (ι→ℂ) q}

def InsideTuple : {q : ℕ} → (I → Tree n (ι→ℂ) q) → Prop
  | 0,_ => True
  | q+1,D => (∀ (i : Fin (n+1)),i.val = q → ∀ s ∈ C.active i,s.InsideTuple (Tree.feed D) S) ∧
      (∀ j ∈ C.edge q,∃ K ⊆ S,IsCompact K ∧ ∀ᶠ z in j.l,Tree.feed (Tree.centers D) (j.after z) ∈ K) ∧
      InsideTuple (Tree.centers D)

variable {C S}

lemma Inside.tuple {s : I → Set ℂ} (h : ∀ i,C.Inside (s i) (D i)) :
    C.InsideTuple (Set.pi univ s) D := by
  induction q with
  | zero => trivial
  | succ q ih =>
    exact ⟨fun k hk r hr => Sight.Inside.tuple (fun j => (h j).1 k hk r hr),
      fun r hr => Sight.inside_box (fun j => (h j).2.1 r hr),ih (fun j => (h j).2.2)⟩

theorem InsideTuple.operands (h : C.InsideTuple S D) (hd : ∀ i,C.panel.Fits J (D i)) :
    C.panel.Operands S D := by
  induction q with
  | zero => exact fun _ _ => C.fields_zero
  | succ q ih =>
    refine ⟨fun g hg => C.fields_iff.mpr fun i hi s hs => ?_,h.2.1,ih h.2.2 (fun i => (hd i).next 0)⟩
    exact Sight.Tests.operate_tuple (fun j => (C.fields_iff.mp (hd j).root) i hi s hs)
      (h.1 i (Nat.succ.inj hi) s hs) hg

theorem InsideTuple.operation [DecidableEq I] (h : C.InsideTuple S D) (hd : ∀ i,C.panel.Fits J (D i))
    (hc : ∀ i,(D i).Clean) (ht : MapsTo (Tree.tipFeed D) J S) {g : (I→ℂ) → ℂ} (hg : AnalyticOnNhd ℂ g S) :
    C.panel.Fits J (Tree.operation D hc g) :=
  Panels.Fits.operation hd hc ht (h.operands hd) hg

end Hilbert16.Flags.Layout.Register

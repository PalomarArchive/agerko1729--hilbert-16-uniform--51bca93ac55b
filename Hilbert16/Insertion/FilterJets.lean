module

public import Hilbert16.Insertion.GapTransfer

@[expose] public section

/-! Restriction and descent for comparisons at a fixed order. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Implicit
variable {V E F G : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {ι : Type*} {l : Filter ι} {x y : ι → V} {U : ι → ℝ} {k : ℕ} {a b c d : ℝ}

variable {κ : Type*} {p : Filter κ} {σ : κ → ι} {f g : V → E}

theorem gap_pull (h : JetGap l U x y k a f g) (hs : Tendsto σ p l) :
    JetGap p (U ∘ σ) (x ∘ σ) (y ∘ σ) k a f g := by
  induction k generalizing E with
  | zero => exact fun d hd => hs.eventually (h d hd)
  | succ k ih => exact ⟨(ih h.lower).value,ih h.2⟩

theorem rate_pull (h : JetRate l U x 0 k a f) (hs : Tendsto σ p l) :
    JetRate p (U ∘ σ) (x ∘ σ) 0 k a f := by
  induction k generalizing E a with
  | zero => exact fun d hd => hs.eventually (h d hd)
  | succ k ih => exact ⟨(ih h.lower).value,hs.eventually h.2.1,ih h.2.2⟩

theorem jets_pull (h : Jets l U a x y k f g) (hs : Tendsto σ p l) :
    Jets p (U ∘ σ) a (x ∘ σ) (y ∘ σ) k f g :=
  let K := PairRate.of_jets h
  PairRate.jets ⟨rate_pull K.left hs,rate_pull K.right hs,gap_pull K.gap hs⟩

theorem all_filters {P : ι → Prop} (h : ∀ u : Ultrafilter ι, (u : Filter ι) ≤ l → ∀ᶠ i in (u : Filter ι), P i) :
    ∀ᶠ i in l, P i := by
  rw [eventually_iff,← le_principal_iff,le_iff_ultrafilter]
  exact fun u hu => le_principal_iff.mpr (h u hu)

theorem jets_descent (h : ∀ u : Ultrafilter ι, (u : Filter ι) ≤ l → Jets u U a x y k f g) :
    Jets l U a x y k f g := by
  induction k generalizing E with
  | zero =>
    exact ⟨fun d hd => all_filters fun u hu => (h u hu).value.left d hd,
      fun d hd => all_filters fun u hu => (h u hu).value.right d hd,
      fun d hd => all_filters fun u hu => (h u hu).value.diff d hd⟩
  | succ k ih =>
    exact ⟨(ih fun u hu => (h u hu).lower).value,all_filters fun u hu => (h u hu).2.1,
      all_filters fun u hu => (h u hu).2.2.1,ih fun u hu => (h u hu).2.2.2⟩

theorem jets_weaken (h : Jets l U a x y k f g) (hb : b ≤ a) : Jets l U b x y k f g :=
  ((PairRate.of_jets h).weaken le_rfl (add_le_add_right hb 0)).jets

theorem jets_symm (h : Jets l U a x y k f g) : Jets l U a y x k g f := (PairRate.of_jets h).symm.jets

theorem jets_trans {h : V → E} {z : ι → V}
    (hf : Jets l U a x y k f g) (hg : Jets l U a y z k g h) (hu : Tendsto U l atTop) :
    Jets l U a x z k f h :=
  let F := PairRate.of_jets hf
  let G := PairRate.of_jets hg
  PairRate.jets ⟨F.left,G.right,F.gap.trans G.gap hu⟩

end Hilbert16.Insertion

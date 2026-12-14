module

public import Hilbert16.Flags.Segment.Master
public import Hilbert16.Flags.Differentiate.Iterate
public import Hilbert16.Flags.Crossing

@[expose] public section

/-! Transport both transition estimates to the actual restored
input at a junction. The buffer threshold for a fixed order
is uniform in the test family. -/

noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.Layout
open Transfer Expansion Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β}
  {f : Frame α} {n q : ℕ} {M B A p U : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {drift : Option ℝ} {T : L.Moving m A B U p drift}
  {g : β × ℂ → Point n (ι→ℂ)} {D : Tree n (ι→ℂ) (q+1)} {h : q+1 ≤ n+1}

lemma crossing_sideTail {X Y : Type} (g : X → Point n Y) (D : Tree n Y (q+1)) (i) (d : ℝ) :
    Tree.crossingError g g (coord i ∘ g) D d = sideTail i D d ∘ g := by
  funext x
  simp only [Tree.crossingError,Collars.errorAt,sideTail,sidePiece,comp_apply,Pi.sub_apply,Pi.mul_apply,Finset.sum_apply]
  rfl

attribute [local irreducible] sampleBorder
variable [l.NeBot] (hd : L.BorderTree y bg D h) (hc : L.FreezeContext M y bg) (hp : 2 ≤ U)
include hd hc hp

theorem BorderTree.narrow_crossing [m.NeBot] (ht : T.MasterTrial y bg (top h) g) (k : ℕ) :
    Tree.Crossing g g (coord (top h) ∘ g) (T.narrow (top h) k) D := by
  refine (Tree.crossing_iff _ _ _).mpr fun d => ?_
  rw [crossing_sideTail]
  have hw := (ht.narrow hc hp).mono_left (T.narrow_later _ (Nat.zero_le k))
  obtain ⟨C,hC⟩ := hd.1 false d
  exact ⟨C,hw.eventually hC⟩

theorem BorderTree.flank_crossing (d B : ℝ) :
    ∀ᶠ A in atTop, ∃ S ∈ l,∀ {β : Type} {m : Filter β} {p : ℝ} {drift : Option ℝ}
      (T : L.Moving m A B U p drift) {g : β × ℂ → Point n (ι→ℂ)},
      (∀ᶠ x in m,T.a x ∈ S) → T.MasterTrial y bg (top h) g → ∀ k,Expansion.Estimate (T.flank (top h) k) (height (top h) ∘ g)
        (Tree.crossingError g g (coord (top h) ∘ g) D d) d := by
  obtain ⟨C,hC⟩ := hd.1 true d
  filter_upwards [Moving.uniform_flanks hc hp hC B] with A hA
  obtain ⟨S,hS,hA⟩ := hA
  refine ⟨S,hS,fun {β} {m} {p} {drift} T {g} ha ht k => ?_⟩
  rw [crossing_sideTail]
  exact ⟨C,(hA T ha ht).filter_mono (T.flank_later _ (Nat.zero_le k))⟩

end Hilbert16.Flags.Layout

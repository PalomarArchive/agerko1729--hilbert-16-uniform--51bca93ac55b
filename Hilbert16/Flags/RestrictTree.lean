module

public import Hilbert16.Flags.Atom

@[expose] public section

/-! Restricting common domains and adding certified transfer trees. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Transfer.Tree
open Flags
variable {n q : ℕ} {Y : Type} (D E : Tree n Y q)

def plus := sum Finset.univ fun i : Bool => if i then D else E

@[simp] lemma plus_root : (D.plus E).root = D.root + E.root := by
  simp [plus,sum_root]

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J K : Set Y} {D E}

lemma Legal.restrict (h : D.Legal J) (hk : K ⊆ J) : D.Legal K := by
  induction D with
  | pair => exact fun σ _ hx => h σ _ (hk hx)
  | step V S H ih => exact ⟨h.1,fun t => ih _ (h.2 t)⟩

theorem formal_plus {R : Type*} [CommRing R] (φ : Read J R) (hd : D.Legal J) (he : E.Legal J) :
    (D.plus E).formal φ = D.formal φ + E.formal φ := by
  unfold plus
  rw [formal_sum φ _ (by intro i _; cases i <;> assumption)]
  simp

end Hilbert16.Transfer.Tree

namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type*} {β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K W : Set Y} {h : q ≤ n+1} {D E : Tree n Y q}
  {F G : Point n Y → ℂ}

lemma Moving.Inputs.mono {T : L.Moving m A B U p} {ord : β × ℂ → Y}
    (hi : T.Inputs bg K W ord) (hk : K ⊆ J) : T.Inputs bg J W ord :=
  ⟨hi.subset.trans hk,hi.band,hi.background,hi.control⟩

theorem Certified.restrict (hf : L.Certified bg J D h) (hk : K ⊆ J) : L.Certified bg K D h := by
  refine ⟨hf.legal.restrict hk,?_⟩
  filter_upwards [hf.fits] with A hf
  intro β m _ B U p T ord W hi
  exact hf T (hi.mono hk)

theorem HoloAll.restrict (hf : L.HoloAll A bg J F) (hk : K ⊆ J) : L.HoloAll A bg K F := by
  intro β m _ B U p T ord W hi
  exact hf T (hi.mono hk)

theorem Certified.sum {I : Type*} (s : Finset I) {D : I → Tree n Y q}
    (hf : ∀ i ∈ s, L.Certified bg J (D i) h) : L.Certified bg J (Tree.sum s D) h := by
  have hl := fun i hi => (hf i hi).legal
  refine ⟨Tree.legal_sum _ hl,?_⟩
  filter_upwards [(eventually_all_finset s).mpr (fun i hi => (hf i hi).fits)] with A hf
  intro β m _ B U p T ord W hi
  exact T.fits_sum s hl (fun i hj => hf i hj T hi)

theorem Certified.plus (hd : L.Certified bg J D h) (he : L.Certified bg J E h) :
    L.Certified bg J (D.plus E) h :=
  Certified.sum _ (by intro i _; cases i <;> assumption)

theorem HoloAll.add (hf : L.HoloAll A bg J F) (hg : L.HoloAll A bg J G) : L.HoloAll A bg J (F+G) := by
  intro β m _ B U p T ord W hi
  filter_upwards [hf T hi,hg T hi] with x hf hg using hf.add hg

end Hilbert16.Flags.Layout

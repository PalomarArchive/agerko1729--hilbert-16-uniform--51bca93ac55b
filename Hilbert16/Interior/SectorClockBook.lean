module

public import Hilbert16.Interior.SectorBuffers

@[expose] public section

/-! # The ratio catalogue at the primary clock -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace Canvas
open Moving Sector
variable {r i t : Fin (n+1)} (P : L.Canvas bg J) {V : Point n Y → ℂ}
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}

namespace Pivots
variable [l.NeBot] {D : Pivots L r} {s : ℝ} {P} (h : D.Book P s) (E : L.View bg J r)

include h in
lemma Book.primary : P.Prepared E.book := by
  intro A hA ⟨⟨j,hj,hl⟩,k⟩
  have ht := le_prev ((L.child_lt hj).trans_le hl)
  change Buffers A (extend (prev r).isLt (E.move (⟨j,hj,hl⟩,k)))
  unfold View.move
  split
  next he =>
    change Buffers A (extend (prev r).isLt (exponent (prev r) (L.coeff j-L.coeff k)))
    obtain ⟨_,u,hu,hv⟩ := L.head_difference hj he.2 he.1
    have hp : Through (L.coeff j-L.coeff k) (prev r) := ⟨_,hu.trans ht,hv⟩
    rw [extend_exponent hp.support]
    exact h.gap hA _ _
  change Buffers A (extend (prev r).isLt (exponent (prev r) (L.coeff j)))
  rw [extend_exponent (fun _ hx => (L.coeff_le_child hx).trans ht)]
  exact (h.coeff _ hA).buffers

omit [l.NeBot] in
lemma proper_view (w : Point n Y) (hw : w∈L.proper bg) : E.Good w := by
  intro j hj hl
  have ht := le_prev ((L.child_lt hj).trans_le hl)
  rw [hw _ hj,Complex.exp_add]
  congr 1
  change _ = Catalogue.word (prev r) (exponent (prev r) (-L.coeff j)) w
  rw [word_full (d:=-L.coeff j) (fun _ he => (L.coeff_le_child (neg_ne_zero.mp he)).trans ht)]
  simp

variable [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
include h in
lemma Book.normalized (W : E.Clock) {ρ : ℝ} (hd : L.dep i) (hi : i ≤ r) :
    P.Normal (fun w => W.high i ρ w/w.1 i) r.isLt.le (fun _ => ρ) :=
  (P.plain (h.primary E) (W.normalized (proper_view E) hd hi)).lower E.nonzero

include h E in
lemma Book.inverse (hd : L.dep i) (hi : i ≤ r) :
    P.Normal (fun w => (w.1 i)⁻¹) r.isLt.le (fun _ => 0) :=
  (P.plain (h.primary E) (E.inverse (proper_view E) hd hi)).lower E.nonzero

end Pivots
end Canvas
end Hilbert16.Flags.Layout

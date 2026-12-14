module

public import Hilbert16.Interior.SectorPivotInner

@[expose] public section

/-! # A finite set of buffer conditions for additive actions -/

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
variable (D : Pivots L r) {s : ℝ}

structure Book (s : ℝ) : Prop where
  gap : ∀ {A},P.SafeBook A → L.GapBuffer A
  coeff : ∀ j,P.Ready (L.coeff j)
  diff : ∀ j k,P.Ready (L.coeff j-L.coeff k)
  slow : P.Ready (s • D.gap)
  logSlow : ∀ j,P.Ready (s • D.gap-L.coeff j)
  logOne : ∀ j,P.Ready (D.gap-L.coeff j)

def canvas (s : ℝ) (bg : Fin (n+1) → Y → ℂ) (J : Set Y) (c : Fin (n+1) → ℝ) (M : ℝ) : L.Canvas bg J where
  SafeBook A := 0 < A ∧ M ≤ A ∧ Shield A c ∧ Shield A (s • D.gap) ∧
    ∀ j,Shield A (L.coeff j) ∧ Shield A (s • D.gap-L.coeff j) ∧ Shield A (D.gap-L.coeff j) ∧
      ∀ k,Shield A (L.coeff j-L.coeff k)
  positive := And.left
  safeBook := (eventually_gt_atTop _).and ((eventually_ge_atTop _).and ((shielded _).and ((shielded _).and
    (eventually_all.mpr fun _ => (shielded _).and ((shielded _).and ((shielded _).and
      (eventually_all.mpr fun _ => shielded _)))))))

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
theorem canvas_book (c : Fin (n+1) → ℝ) (M : ℝ) : D.Book (D.canvas s bg J c M) s where
  gap h i j := ((h.2.2.2.2 i).2.2.2 j).buffers
  coeff i _ h := (h.2.2.2.2 i).1
  diff i j _ h := (h.2.2.2.2 i).2.2.2 j
  slow h := h.2.2.2.1
  logSlow i _ h := (h.2.2.2.2 i).2.1
  logOne i _ h := (h.2.2.2.2 i).2.2.1

variable {D P}
omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
lemma Book.one (h : D.Book P s) : D.Book P 1 :=
  ⟨h.gap,h.coeff,h.diff,by rw [one_smul]; exact h.diff r D.t,by rw [one_smul]; exact h.logOne,h.logOne⟩

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
lemma Book.over (h : D.Book P s) {X : Type} (S : Set X) : D.Book (P.over S) s :=
  ⟨h.gap,h.coeff,h.diff,h.slow,h.logSlow,h.logOne⟩

end Pivots
end Canvas
end Hilbert16.Flags.Layout

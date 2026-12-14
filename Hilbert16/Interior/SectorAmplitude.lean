module

public import Hilbert16.Interior.SectorSplice
public import Hilbert16.Interior.SectorCharge

@[expose] public section

/-! # Analytical units multiplying a single positive generator -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace Canvas
open Moving
variable {r i t : Fin (n+1)} (P : L.Canvas bg J) {V : Point n Y → ℂ}
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}

structure Amplitude where
  c : Fin (n+1) → ℝ
  j : Fin (n+1)
  head : Head c j
  ready : P.Ready c
  unit : Y → ℂ
  hol : AnalyticOnNhd ℂ unit J

namespace Amplitude
variable {P} (D : P.Amplitude)

def value (w : Point n Y) := weighted D.c w * D.unit w.2

lemma normal [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] (h : D.j ≤ i) :
    P.Normal D.value i.isLt (fun _ => 0) := by
  have hu : Through D.c i := ⟨D.j,h,D.head⟩
  let N : Catalogue i Unit := ⟨fun _ => exponent i D.c,fun _ => exponent_pos h D.head⟩
  have ht : P.Prepared N := by
    intro A hA _
    change Buffers A (extend i.isLt (exponent i D.c))
    rw [extend_exponent hu.support]
    exact (D.ready hA).buffers
  refine P.plain ht (((Catalogue.Plain.coord (C:=N) ()).mul (.ord D.hol)).congr ?_ (by simp))
  intro x _
  change Catalogue.word i (exponent i D.c) x * _ = _
  rw [word_full hu.support]; rfl

variable (h : T.Inputs bg J K ord) (hA : P.SafeBook A) (hi : D.j ≤ i)
include h hi

omit hi in
lemma bound : ∃ M ≥ (0:ℝ),∀ᶠ x in T.points 0 (T.zone i),‖D.unit (ord x)‖ ≤ M := by
  obtain ⟨M,hM⟩ := h.band.compact.exists_bound_of_continuousOn (D.hol.continuousOn.mono h.subset)
  exact ⟨|M|,abs_nonneg _,(h.band.higher (Fin.zero_le i)).mem.mono fun _ hx => (hM _ hx).trans (le_abs_self _)⟩

include hA in
lemma limit : Tendsto (T.eval ord D.value) (T.points 0 (T.zone i)) (𝓝 0) := by
  obtain ⟨M,hM,hb⟩ := D.bound h (i:=i)
  have he := ((Ready.small (ord:=ord) D.head D.ready hA).mono_left (T.zone_le hi 0)).norm.mul_const M
  rw [norm_zero,zero_mul] at he
  refine squeeze_zero_norm' ?_ he
  filter_upwards [hb] with x hx
  change ‖T.eval ord (weighted D.c) x * D.unit (ord x)‖ ≤ _
  rw [norm_mul]; exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)

lemma analytic : ∀ᶠ x in T.points 0 (T.zone i),AnalyticAt ℂ (T.loose D.value x.1) (x.2,ord x) := by
  have hu : Through D.c i := ⟨D.j,hi,D.head⟩
  have he := (T.layer_hol D.c Finset.univ (fun j _ hj => hu.support j hj) 0).filter_mono (T.sectors 0 i)
  filter_upwards [he,(h.band.higher (Fin.zero_le i)).mem] with x he hx
  exact (he.neg.cexp.comp_of_eq analyticAt_fst rfl).mul ((D.hol _ (h.subset hx)).comp_of_eq analyticAt_snd rfl)

end Amplitude
end Canvas
end Hilbert16.Flags.Layout

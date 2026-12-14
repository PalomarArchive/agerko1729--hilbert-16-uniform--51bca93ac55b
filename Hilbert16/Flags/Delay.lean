module

public import Hilbert16.Flags.SideFilter

@[expose] public section

/-! Delaying the starting point of a moving test preserves
all ordinary and background inputs. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Moving
variable {α : Type*} {β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift) (d : ℕ)

def delay : L.Moving m A B U p drift :=
  { T with
    d := T.stage d
    start := T.back d
    large i := T.stage_large i d
    gaps i j hj := tendsto_atTop_mono (fun x => ((T.D x).gapRate hj).mono (convex_Ici _)
      (T.start x).le (T.back d x).le (T.stage_start d x)) (T.gaps i j hj) }

lemma delay_stage (k) : (T.delay d).stage k = T.stage (d+k) := by
  funext x
  change T.d x+10*(d:ℝ)+10*(k:ℝ) = T.d x+10*((d+k:ℕ):ℝ)
  push_cast; ring

lemma delay_points (k O) : (T.delay d).points k O = T.points (d+k) O := by
  unfold points area
  rw [T.delay_stage]

lemma delay_flank (i k) : (T.delay d).flank i k = T.flank i (d+k) := by
  ext s
  change (∃ ε > (0:ℝ), ∀ᶠ x in (T.delay d).points k (T.zone i), (T.D x.1).margin i x.2 < ε → x ∈ s) ↔ _
  rw [T.delay_points]
  rfl

lemma delay_le (k O) : (T.delay d).points k O ≤ T.points k O := by
  rw [T.delay_points]
  exact T.later (by omega)

@[simp] lemma delay_zero : T.delay 0 = T := by
  have he : T.stage 0 = T.d := by funext x; simp [stage]
  unfold delay
  simp only [he]

lemma delay_delay (k) : (T.delay d).delay k = T.delay (d+k) := by
  unfold delay
  congr 1
  exact T.delay_stage d k

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {bg : Fin (n+1) → Y → ℂ}
  {J K : Set Y} {ord : β × ℂ → Y} {T}

lemma Inputs.delay (h : T.Inputs bg J K ord) : (T.delay d).Inputs bg J K ord :=
  ⟨h.subset,⟨h.band.compact,h.band.mem.filter_mono (T.delay_le _ _ _),
    h.band.hol.filter_mono (T.delay_le _ _ _)⟩,h.background.filter_mono (T.delay_le _ _ _),h.control⟩

end Hilbert16.Flags.Layout.Moving

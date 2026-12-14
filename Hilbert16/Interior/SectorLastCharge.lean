module

public import Hilbert16.Interior.SectorReleaseAt

@[expose] public section

/-! # Two possibilities when the series charge is the first variable to release -/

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

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] {J' : Set Z} {g : Y → Z}
    {b s δ ρ a : ℝ} (H : Row J' b s)

variable [CompleteSpace Z] [CompleteSpace Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] {P H}
namespace Window
variable (D : P.Window H r t ρ) (ha : 0 ≤ a) (hc : D.X.j = t)

include ha hc in
theorem static_release (ho : IsOpen J') (hB : AnalyticOnNhd ℂ (bg r) J) (F : ℕ → Y → ℂ) (hf : ∀ j,AnalyticOnNhd ℂ (F j) J)
    (he : ∀ j,D.coeff j = F j ∘ Prod.snd) : P.Normal (D.value a) r.isLt.le (F 0) := by
  refine D.release_at ha hc D.coeff (fun _ => Flat.self _) (c:=F) (fun j => ?_) ?_ ho hB
  · rw [he]; exact P.ordinary (hf j) _
  intro i h₁ h₂ β m _ A B U p T ord K h hA l hl y hy ho
  rw [he]; exact (hf 0 y (h.subset hy)).continuousAt.tendsto.comp ho

include ha hc in
theorem fixed_release (ho : IsOpen J') (hB : AnalyticOnNhd ℂ (bg r) J) (E : Carrier J) (hi : i ≤ t) (hd : L.dep i)
    (hr : P.Ready (L.coeff i)) (hb : AnalyticOnNhd ℂ (bg i) J)
    (he : ∀ j,D.coeff j = E.fixed H j D.g i) :
    P.Normal (D.value a) r.isLt.le (H.jet 0 0 ∘ D.g) := by
  let c := fun j => H.jet j 0 ∘ D.g
  have hl (v) (h₁ : t ≤ v) (_h₂ : v < r) : P.Converges v (D.coeff 0) (c 0) := by
    rw [he]
    exact E.fixed_limit P H 0 D.analytic D.maps (hi.trans h₁)
  rcases hi.lt_or_eq with hi|rfl
  · refine D.release_at ha hc D.coeff (fun _ => Flat.self _) (c:=c) ?_ hl ho hB
    intro j
    rw [he]
    have hv := ((Fin.zero_le i).trans_lt hi).ne'
    exact (E.fixed_normal P H j D.analytic D.maps (le_prev hi)
      ((prev_lt hv).trans_le (Fin.le_last _)) hd hr hb ho).lower hv
  let k := E.base H.A
  have hk : 0 < k := div_pos (zero_lt_one.trans_le H.large) (half_pos E.pos)
  let δ := (1/4)/k
  have hp : 0 < δ := div_pos (by norm_num) hk
  have hδ : E.base H.A*δ ≤ 1/4 := le_of_eq (mul_div_cancel₀ _ hk.ne')
  refine D.release_at ha hc (fun j => smooth i δ (E.scaled (H.jet j) D.g)) ?_ (c:=c) ?_ hl ho hB
  · intro j; rw [he]; exact E.fixed_flat P H j D.maps hp hδ
  exact fun j => E.supported P (H.fixed j) D.analytic D.maps hd hr hb hp hδ ho

end Window
end Canvas
end Hilbert16.Flags.Layout

module

public import Hilbert16.Interior.SectorEscape
public import Hilbert16.Transfer.Matched.Anchor

@[expose] public section

/-! # Ordinary centres of the separated endpoints -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace Canvas
open Moving Sector
variable {r i t : Fin (n+1)} (P : L.Canvas bg J) {V : L.View bg J r} {D : Pivots L r} {s : ℝ}
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}

namespace Gauge
open Interior Function Metric
variable {P} (G : Gauge D V) {a : Filter (Point n Y)} {b C : ℝ}


theorem matching_book (s : ℝ) : ∃ P : L.Canvas bg J,D.Book P s ∧ G.FitsBook P := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp G.buffered
  exact ⟨D.canvas s bg J 0 M,D.canvas_book _ _,fun hA => hM _ hA.2.1⟩

variable {y : Y} {e : Bool}

theorem anchor (ht : D.t=0 → 2*b < D.u) (hy : y∈J) (e : Bool) : Contour.Anchor e b (G.optional y) := by
  intro w hw
  by_cases he : D.t=0
  swap; · simp [optional,he] at hw
  have hh : G.centre y = w := by simpa [optional,he] using hw
  have hu := G.centre_near hy
  rw [hh] at hu
  have hr := neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans hu.le)
  rw [Complex.sub_re,Complex.ofReal_re] at hr
  have hp : 0 < w.re := by linarith [D.small]
  refine ⟨by linarith [ht he,(le_abs_self w.re).trans (Complex.abs_re_le_norm w)],hp,
    Contour.direction_of_near (z:=(D.u:ℂ)) hp ?_ ?_⟩
  · cases e <;> simp [Contour.im]
  rw [Complex.norm_real,Real.norm_of_nonneg D.small.le]; linarith [D.small]

theorem focus (hs : 0 < s) (ht : D.t=0 → 4*max 1 b < D.u)
    (hl : a ≤ G.signed e) (hy : y∈J) (hf : Tendsto Prod.snd a (𝓝 y)) :
    Contour.Focus a G.site Tree.sign e (G.optional y) b s := by
  have h := G.flight
  have hv := hl.trans (G.signed_le e)
  refine ⟨fun he => ?_,fun w hw => ?_,?_,?_,?_⟩
  · exact (h.inner_large (fun ht => by simp [optional,ht] at he)).mono_left hv
  · have he : D.t=0 := by by_contra he; simp [optional,he] at hw
    have hu : G.centre y = w := by simpa [optional,he] using hw
    have hp := G.anchor (b:=1) (fun _ => by linarith [ht he,le_max_left 1 b]) hy e w hw
    have hr : w ∈ (half e b).region := by
      have hd : ‖(D.u:ℂ)‖ = D.u := by simp [abs_of_pos D.small]
      refine Contour.sector_of_near (z:=(D.u:ℂ)) D.small.le ?_ ?_ (by rw [hd]; exact ht he)
      · cases e <;> simp [Contour.im]
      rw [hd,← hu]; linarith [G.centre_near hy,D.small]
    refine ⟨hr,hp.1,?_,(G.sign e).filter_mono hl⟩
    change Tendsto G.q a (𝓝 w)
    have hx : G.q = G.secondary.a ∘ Prod.snd := funext fun w => by simp [q,he]
    rw [hx,← hu,centre,ite_eq_left he]
    exact (G.secondary.analytic _ hy).continuousAt.tendsto.comp hf
  · exact ((h.slow hs).mono_left hv).congr' (.of_forall fun w => (G.slow_eq s w).symm)
  · refine ((h.stretch s).mono_left hv).congr' ?_
    filter_upwards [h.plane.filter_mono hv,h.node.filter_mono hv] with w hw hn
    exact (G.stretch_eq hw hn s).symm
  exact ((h.drift hs).mono_left hv).congr' (.of_forall fun w => by rw [drift,← G.slow_eq]; rfl)

end Gauge
end Canvas
end Hilbert16.Flags.Layout

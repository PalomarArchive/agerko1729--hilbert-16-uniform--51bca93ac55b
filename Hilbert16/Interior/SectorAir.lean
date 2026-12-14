module

public import Hilbert16.Interior.SectorFlight

@[expose] public section

/-! # Every buffered upper band supplies a separated flight -/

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

variable (h : T.Inputs bg J K ord)

include h in
lemma sector_log (hi : L.dep i) (ht : i ≤ r) :
    ∀ᶠ x in T.points 0 (T.zone r),0 < (T.Z i x).re ∧ 0 ≤ Contour.im (T.tag x) (T.Z i x) ∧
      Complex.log (T.Z i x) = linear (L.coeff i) (T.point ord x)+bg i (ord x) := by
  have hb := T.zone_le ht 0
  filter_upwards [((T.re_large i 0).eventually_gt_atTop 0).filter_mono hb,(T.sign_eq i 0).filter_mono hb,
    (T.here 0 (T.sector i)).filter_mono (hb.trans (T.sectors 0 i)),
    h.background.filter_mono (T.zone_le (Fin.zero_le r) 0)] with x hx he hs ho
  refine ⟨hx,?_,?_⟩
  · rw [show T.tag x = _ from he]; exact Contour.sign_im _
  have hy : |(T.logScale i x).im| ≤ Real.pi/2 := hs.1.2.2
  rw [show T.Z i x = Complex.exp (T.logScale i x) from rfl,
    Complex.log_exp (by linarith [(abs_le.mp hy).1,Real.pi_pos]) (by linarith [(abs_le.mp hy).2,Real.pi_pos]),
    T.log_rewrite hi,ho _ hi]
  rfl

lemma right_near {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : ‖z-(r:ℂ)‖ ≤ r/2) : 0 < z.re := by
  have he := neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans hz)
  rw [Complex.sub_re,Complex.ofReal_re] at he
  linarith

def Buffered (A : ℝ) := 0 < A ∧ G.primary.mass/A < D.v/2 ∧ (∑ j∈Finset.Iio D.t,|G.secondary.c j|)/A < D.u/2

theorem buffered : ∀ᶠ A in atTop,G.Buffered A := by
  exact (eventually_gt_atTop _).and
    (((tendsto_id.const_div_atTop _).eventually_lt_const (half_pos D.large)).and
    ((tendsto_id.const_div_atTop _).eventually_lt_const (half_pos D.small)))

variable (hA : G.Buffered A)
include h hA

lemma at_plane : ∀ᶠ x in T.points 0 (T.zone r),G.Plane (T.point ord x) := by
  have hy := ((h.band.higher (Fin.zero_le r)).mem).mono fun _ hw => h.subset hw
  have hz : ∀ᶠ x in T.points 0 (T.zone r),let w := T.point ord x
      0 < (D.clock w).re ∧ 0 ≤ Contour.im (T.tag x) (D.clock w) ∧ 0 < (G.q w).re ∧
        Complex.log (D.clock w) = linear (L.coeff D.t) w+D.base bg w.2 := by
    by_cases he : D.t=0
    · filter_upwards [hy] with x hx
      have ht := G.near he _ hx
      have hu := right_near D.small (by linarith [D.small] : ‖G.secondary.a (ord x)-(D.u:ℂ)‖ ≤ D.u/2)
      cases hv : T.tag x <;> simp [Pivots.clock,Pivots.zero_coeff,Pivots.base,Contour.im,he,q,linear,hu,Moving.point]
    obtain ⟨M,hM⟩ := G.secondary.bounded (s:=D.t) h
    have hf := T.action_lower G.secondary.c (ρ:=D.u) (d:=D.u/2) hA.1 (by linarith [hA.2.2]) hM
    filter_upwards [sector_log h (D.valid he) D.lt.le,hf.filter_mono (T.zone_le D.lt.le 0)] with x hx hh
    simp only [Pivots.clock,Pivots.base,he,↓reduceIte,q]
    exact ⟨hx.1,hx.2.1,(mul_pos (half_pos D.small) hx.1).trans_le hh,hx.2.2⟩
  filter_upwards [hy,hz,sector_log h D.high le_rfl,G.primary.high_lower h hA.1 hA.2.1] with x hx hz hr hu
  refine ⟨hx,hr.1,hz.1,hr.2.1,hz.2.1,(mul_pos (half_pos D.large) hr.1).trans_le hu,hz.2.2.1,?_⟩
  change D.height bg _ = Complex.log ((D.v:ℂ)*T.Z r x)-Complex.log ((D.u:ℂ)*_)
  rw [Complex.log_ofReal_mul D.large (right_ne hr.1),Complex.log_ofReal_mul D.small (right_ne hz.1),
    hr.2.2,hz.2.2.2,Pivots.height,Pivots.gap,linear_sub,Pivots.level]
  simp only [Moving.point]
  ring

end Gauge
end Canvas
end Hilbert16.Flags.Layout

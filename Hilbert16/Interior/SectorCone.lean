module

public import Hilbert16.Transfer.Slow.Optimal
public import Hilbert16.Interior.SectorTransfer
public import Hilbert16.Flags.Freezing.Endpoint
public import Hilbert16.Transfer.Freeze.Clock

@[expose] public section

/-! The upper contour cone persists under exponentially small
ambient perturbations of all the coordinates. -/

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

private lemma ratio_gap {X : Type} {m : Filter X} {F G H : X → ℂ} {u : ℂ}
    (h : Tendsto (fun x => F x/G x) m (𝓝 u)) (hg : Tendsto (fun x => ‖G x‖) m atTop)
    (hd : Tendsto (fun x => H x-F x) m (𝓝 0)) : Tendsto (fun x => H x/G x) m (𝓝 u) := by
  have hi : Tendsto (fun x => (G x)⁻¹) m (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [norm_inv,comp_def] using tendsto_inv_atTop_zero.comp hg)
  simpa only [sub_mul,sub_add_cancel,zero_mul,zero_add,div_eq_mul_inv] using (hd.mul hi).add h

variable (h : T.Inputs bg J K ord) (hA : G.Buffered A) (hi : r ≤ i) (e : ℝ)
include h hi

lemma q_gap : Tendsto (fun v => G.q v.2-G.q (T.point ord v.1)) (T.halo ord i e) (𝓝 0) := by
  by_cases ht : D.t=0
  · simp only [q,ht,↓reduceIte]
    exact (h.ord_change i e G.secondary.analytic).gap (T.halo_large ord i e)
  simp only [q,ht,↓reduceIte]
  exact G.secondary.high_gap h (D.lt.le.trans hi) D.u e

include hA
lemma halo_inner (hJ : IsOpen J) (hb : D.t=0 → 2*b < D.u) :
    ∀ᶠ v in T.halo ord i e,0 < (G.q v.2).re ∧
      -(G.q v.2).re/250 < Contour.im (T.tag v.1) (G.q v.2) ∧ b < ‖G.q v.2‖ := by
  by_cases ht : D.t=0
  · filter_upwards [h.band.halo_open i e hJ h.subset] with v hy
    have hv : ‖G.q v.2-(D.u:ℂ)‖ < D.u/2000 := by simpa only [q,ht,↓reduceIte] using G.near ht _ hy
    have hx := right_near D.small (show ‖G.q v.2-(D.u:ℂ)‖ ≤ D.u/2 by linarith [D.small])
    have hn := norm_sub_norm_le (D.u:ℂ) (G.q v.2)
    rw [Complex.norm_real,Real.norm_of_nonneg D.small.le,norm_sub_rev] at hn
    refine ⟨hx,Contour.direction_of_near (z:=(D.u:ℂ)) hx ?_ ?_,by linarith [D.small,hb ht]⟩
    · cases T.tag v.1 <;> simp [Contour.im]
    rw [Complex.norm_real,Real.norm_of_nonneg D.small.le]
    linarith [D.small]
  let H := G.flight
  have hm := (T.halo_zone ord i e).mono_right (T.zone_le hi 0)
  have hp := (G.motion h hA).comp hm
  have hz := ratio_gap ((H.lower ht).comp hp) ((H.size ht).comp hp) (G.q_gap h hi e)
  obtain ⟨_,hM⟩ := G.secondary.bounded (s:=D.t) h
  have h₁ := T.action_lower G.secondary.c (ρ:=D.u) (d:=D.u/2) hA.1 (by linarith [hA.2.2]) hM
  have hr : Tendsto (fun x => (G.q (T.point ord x)).re) (T.points 0 (T.zone D.t)) atTop := by
    simp only [q,ht,↓reduceIte]
    exact tendsto_atTop_mono' _ h₁ ((T.re_large D.t 0).const_mul_atTop (half_pos D.small))
  have hv := (hr.comp (hm.mono_right (T.zone_le D.lt.le 0))).atTop_add
    (Complex.continuous_re.continuousAt.tendsto.comp (G.q_gap h hi e))
  have hy : Tendsto (fun v => (G.q v.2).re) (T.halo ord i e) atTop := by
    simpa only [comp_apply,Complex.sub_re,add_sub_cancel] using hv
  have ha := hy.eventually_gt_atTop 0
  have hu := Contour.aligned D.small hz ((hp.eventually H.plane).mono fun _ hx => hx.signL) ha
  filter_upwards [ha,hu,hy.eventually_gt_atTop b] with v ha hu hv
  exact ⟨ha,hu,hv.trans_le ((le_abs_self _).trans (Complex.abs_re_le_norm _))⟩

lemma halo_contour (hJ : IsOpen J) (hc : 0 < C) (hb : D.t=0 → 2*max 1 b < D.u) :
    ∀ᶠ v in T.halo ord i e,Contour.Admissible (T.tag v.1) C (G.site v.2) ∧ b < ‖G.q v.2‖ := by
  let H := G.flight
  have hm := (T.halo_zone ord i e).mono_right (T.zone_le hi 0)
  have hp := (G.motion h hA).comp hm
  have hs := H.modulus.comp hp
  have hd := G.primary.high_gap h hi D.v e
  have hu := ratio_gap (H.upper.comp hp) hs hd
  have hv := ratio_gap (H.vanish.comp hp) hs (G.q_gap h hi e)
  have hq := G.halo_inner h hA hi e hJ hb
  have hδ := (h.band.halo_open i e hJ h.subset).mono fun _ hx => G.small _ hx
  have hD : One.Domain (T.halo ord i e) (fun v => G.len v.2) := ((H.domain.pull hp).nearby hd)
  have hr := Contour.aligned D.large hu ((hp.eventually H.plane).mono fun _ hx => hx.signR) (hD.real.eventually_gt_atTop 0)
  have ha : Tendsto (fun v => G.q v.2/G.len v.2) (T.halo ord i e) (𝓝 0) := by
    have he := hv.div hu (Complex.ofReal_ne_zero.mpr D.large.ne')
    rw [zero_div] at he
    exact he.congr' ((hp.eventually H.plane).mono fun _ hw => div_div_div_cancel_right₀ hw.hi_ne _ _)
  exact (Contour.domain (v:=fun v : Ambient β Y n => G.site v.2) (s:=fun v : Ambient β Y n => T.tag v.1)
    hc hD (hq.mono fun _ hx => ⟨hx.1,hx.2.1,(le_max_left 1 b).trans_lt hx.2.2⟩) hr ha hδ).and
    (hq.mono fun _ hx => (le_max_right 1 b).trans_lt hx.2.2)

omit h hA
lemma site_lower (w : Point n Y) : G.site (lowerPoint i w) = G.site w := by
  simp only [site,len,q,G.primary.high_lowerPoint hi,G.secondary.high_lowerPoint (D.lt.le.trans hi)]
  rfl

end Gauge
end Canvas
end Hilbert16.Flags.Layout

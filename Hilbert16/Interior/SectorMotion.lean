module

public import Hilbert16.Interior.SectorAir

@[expose] public section

/-! # The upper test path enters the separated action band -/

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

variable (h : T.Inputs bg J K ord) (hA : G.Buffered A)

omit [m.NeBot] [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
lemma scale_ratio (hi : i < r) :
    Tendsto (fun x => T.Z i x/T.Z r x) (T.points 0 (T.zone r)) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [(T.modulus_order hi (half_pos hε) 0).filter_mono (T.sectors 0 r)] with x hx
  rw [dist_zero_right,norm_div,← T.modulus_eq,← T.modulus_eq,div_lt_iff₀ (show 0 < T.modulus r x from Real.exp_pos _)]
  exact hx.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) (Real.exp_pos _))

include h in
lemma vanish_point : Tendsto (fun x => G.q (T.point ord x)/T.Z r x) (T.points 0 (T.zone r)) (𝓝 0) := by
  by_cases he : D.t=0
  · obtain ⟨M,hM⟩ := G.secondary.bounded (s:=r) h
    refine squeeze_zero_norm' ?_ (((T.modulus_sector r 0).mono_left (T.sectors 0 r)).const_div_atTop M)
    filter_upwards [hM] with x hx
    rw [q,ite_eq_left he,norm_div,← T.modulus_eq]
    exact div_le_div_of_nonneg_right hx (Real.exp_pos _).le
  have hv := (G.secondary.high_tends (s:=D.t) (ρ:=D.u) h).mono_left (T.zone_le D.lt.le 0)
  have hb := hv.mul (scale_ratio (T:=T) D.lt)
  rw [mul_zero] at hb
  refine hb.congr' (.of_forall fun x => ?_)
  change _ * _ = G.q (T.point ord x)/T.Z r x
  rw [q,ite_eq_right he,div_mul_div_cancel₀ (show T.Z D.t x ≠ 0 from Complex.exp_ne_zero _)]
  rfl

include h hA in
theorem motion : Tendsto (T.point ord) (T.points 0 (T.zone r)) G.air := by
  have hp := G.primary.high_domain h hA.1 (hA.2.1.trans (half_lt_self D.large))
  apply Flight.le
  refine ⟨G.at_plane h hA,?_,tendsto_map'_iff.mpr (G.primary.high_tends h),
    tendsto_map'_iff.mpr (G.vanish_point h),?_,⟨tendsto_map'_iff.mpr hp.large,tendsto_map'_iff.mpr hp.cone⟩⟩
  · intro he
    refine tendsto_map'_iff.mpr (((G.secondary.high_tends (s:=D.t) (ρ:=D.u) h).mono_left
      (T.zone_le D.lt.le 0)).congr' (.of_forall fun x => ?_))
    simp [inner,q,Pivots.clock,he,Moving.eval,Moving.point]
  intro he
  refine tendsto_map'_iff.mpr (((T.modulus_sector D.t 0).mono_left
    ((T.zone_le D.lt.le 0).trans (T.sectors 0 D.t))).congr' (.of_forall fun x => ?_))
  simp [T.modulus_eq,Pivots.clock,he,Moving.point]

end Gauge
end Canvas
end Hilbert16.Flags.Layout

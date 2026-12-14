module

public import Hilbert16.Transfer.Side.Border
public import Hilbert16.Transfer.Slopes.Model

@[expose] public section

/-! The buffered flag enters the small-slope domain. On
the collar the slow action per unit modulus dominates every
multiple of the fast action per unit modulus. -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace SmallSlope
variable {r i : Fin (n+1)} {V : L.View bg J r} {I : Type*} {M : Cluster.Letters I}
  {F : Cluster.Family M J} (P : SmallSlope V F)
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}

variable (h : T.Inputs bg J K ord) (hs : P.Safe A)
include h hs

lemma largeShape : ∀ᶠ x in T.points 0 (T.zone r),
    View.Clock.Shape P.ρ (T.modulus r x) (T.cosine r x) (T.eval ord P.Q x) :=
  P.D.shape h le_rfl hs.1 P.rate hs.2.1

lemma slowShape : ∀ᶠ x in T.points 0 (T.zone r),
    View.Clock.Shape P.σ (T.modulus P.s x) (T.cosine P.s x) (T.eval ord P.W x) :=
  (P.E.shape h P.lt.le hs.1 P.slow hs.2.2.1).filter_mono (T.zone_le P.lt.le 0)

lemma lower : ∀ᶠ x in T.points 0 (T.zone r), P.ρ/2*T.re r x ≤ (T.eval ord P.Q x).re :=
  (P.largeShape h hs).mono (fun x ht => by rw [T.radial]; exact ht.lower)

lemma diverges : Tendsto (fun x => (T.eval ord P.Q x).re) (T.points 0 (T.zone r)) atTop :=
  tendsto_atTop_mono' _ (P.lower h hs) ((T.re_large r 0).const_mul_atTop (half_pos P.rate))

lemma delayed : Tendsto (fun x => (T.eval ord P.W x).re) (T.points 0 (T.zone r)) atTop := by
  refine tendsto_atTop_mono' _ ?_ (((T.re_large P.s 0).mono_left (T.zone_le P.lt.le 0)).const_mul_atTop (half_pos P.slow))
  filter_upwards [P.slowShape h hs] with x ht
  rw [T.radial]
  exact ht.lower

lemma spread : ∀ᶠ x in T.points 0 (T.zone r), P.R.K*(T.eval ord P.W x).re < (T.eval ord P.Q x).re/4 := by
  have hn : ∀ᶠ x in T.points 0 (T.zone r), ∀ j ∈ Finset.Iio r, 0 ≤ T.re j x :=
    (eventually_all_finset _).mpr fun j hj =>
      ((T.re_large _ _).eventually_ge_atTop 0).filter_mono (T.zone_le (Finset.mem_Iio.mp hj).le 0)
  filter_upwards [P.lower h hs,P.slowShape h hs,T.buffer _ _,hn] with x ht hw hb hn
  have he : A*T.re P.s x ≤ T.re r x :=
    (mul_le_mul_of_nonneg_left (Finset.single_le_sum hn (Finset.mem_Iio.mpr P.lt)) hs.1.le).trans hb
  have hh := hw.upper
  rw [← T.radial] at hh
  have hv : 0 < T.re P.s x := by rw [T.radial]; exact mul_pos hw.size hw.phase
  linarith only [ht,mul_lt_mul_of_pos_right hs.2.2.2 hv,mul_le_mul_of_nonneg_left he P.rate.le,
    mul_le_mul_of_nonneg_left hh P.R.kpos.le]

lemma domain : One.Domain (T.points 0 (T.zone r)) (T.eval ord P.Q) :=
  P.D.high_domain h hs.1 (hs.2.1.trans (half_lt_self P.rate))

lemma ratio_mul : ∀ᶠ x in T.points 0 (T.zone r), T.eval ord P.slope x*T.eval ord P.Q x = T.eval ord P.W x :=
  (P.largeShape h hs).mono fun _ ht => div_mul_cancel₀ _ ht.ne

theorem region : ∀ᶠ x in T.points 0 (T.zone r),
    P.R.Zone F.A ((T.eval ord P.Q x).re/32) (T.eval ord P.slope x) (T.eval ord P.Q x) := by
  have hp := F.B.pos
  filter_upwards [P.largeShape h hs,P.slowShape h hs,P.spread h hs,
    (T.cosine_order P.lt 0).filter_mono (T.sectors 0 _),P.good h,
    (P.domain h hs).cone.eventually_gt_atTop (128/F.A),P.ratio_mul h hs] with x hv hw he ht hc hd hm
  let z := T.eval ord P.Q x
  have hh := hv.angle hw (H := 1/16) (by norm_num) (by linarith [ht.2])
  change 1/16*z.re*‖T.eval ord P.slope x‖ ≤ _ at hh
  refine ⟨hc,by linarith [hv.first],by linarith [hv.first],?_,by rwa [hm],?_⟩
  · rw [hm]; linarith [hw.first]
  change ‖z‖ < Real.exp (z.re/32*F.A/4)
  change 128/F.A < z.re/Real.log (2+‖z‖) at hd
  rw [div_lt_div_iff₀ hp (Real.log_pos (by linarith [norm_nonneg z]))] at hd
  have ha := Real.exp_lt_exp.mpr (show Real.log (2+‖z‖)<z.re/32*F.A/4 by linarith)
  rw [Real.exp_log (by positivity)] at ha
  linarith

variable {edge : Filter (β × ℂ)} (he : T.Border r edge)
include he

theorem turn (H : ℝ) (hH : 0 ≤ H) : ∀ᶠ x in edge,
    H*(T.eval ord P.Q x).re*‖T.eval ord P.slope x‖ ≤ (T.eval ord P.W x).re := by
  have ht := he.zone
  filter_upwards [(P.largeShape h hs).filter_mono ht,(P.slowShape h hs).filter_mono ht,
    he.turn P.lt (16*H)] with x hv hw hd
  exact hv.angle hw hH hd

theorem transverse : ∀ᶠ x in edge,
    1 ≤ |(T.eval ord P.slope x).im| * ‖T.eval ord P.Q x‖ := by
  have ht := he.zone
  filter_upwards [P.turn h hs he 2 (by norm_num), (P.ratio_mul h hs).filter_mono ht,
    ((P.delayed h hs).eventually_ge_atTop 2).filter_mono ht,(P.largeShape h hs).filter_mono ht] with x h₁ h₂ h₃ h₄
  let z := T.eval ord P.Q x
  let c := T.eval ord P.slope x
  have hv := (neg_le_abs (c.im*z.im)).trans_eq (abs_mul _ _)
  have hw := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (Complex.abs_re_le_norm c)) h₄.first.le
  have hh := mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm z) (abs_nonneg c.im)
  rw [← h₂,Complex.mul_re] at h₁ h₃
  dsimp only [z,c] at hv hw hh
  linarith only [hv,hw,hh,h₁,h₃]

end SmallSlope
end Hilbert16.Flags.Layout

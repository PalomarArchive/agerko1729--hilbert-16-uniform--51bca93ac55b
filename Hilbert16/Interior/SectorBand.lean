module

public import Hilbert16.Interior.SectorCanvas
public import Hilbert16.Interior.ContourPhase
public import Hilbert16.Flags.SpliceRegular

@[expose] public section

/-! # A displaced meromorphic coefficient stays in the original half-sector -/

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

def Local (i : Fin (n+1)) (V : Point n Y → ℂ) :=
  ∀ {β : Type} {m : Filter β} [m.NeBot] {A B U p : ℝ} (T : L.Moving m A B U p)
    {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord → P.SafeBook A →
    ∃ C : ℝ,∀ᶠ x in T.points 0 (T.annulus i), AnalyticAt ℂ (T.loose V x.1) (x.2,ord x) ∧ ‖T.eval ord V x‖ ≤ C

variable {P}
theorem Local.valid [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] (h : P.Local i V) : P.Valid i V := by
  intro β m _ A B U p T ord K hi hs
  obtain ⟨C,h⟩ := h T hi hs
  have hb := h.mono fun _ hx => hx.2
  refine ⟨Regular.row_of (Regular.of_hol ?_ (.bounded hb)),h.mono (fun _ hx => hx.1.restrictScalars.contDiffAt),
    (PoleSmall.const C).mono (hb.mono fun _ hx => by rw [abs_norm]; exact hx.trans (le_abs_self _))⟩
  filter_upwards [h,(hi.band.higher (Fin.zero_le i)).hol.filter_mono (T.annulus_zone i 0)] with x hx hv
  exact hx.1.comp_of_eq (analyticAt_id.prod hv) rfl

structure Carrier (J : Set Y) where
  val : Y → ℂ
  rate : ℝ
  pos : 0 < rate
  analytic : AnalyticOnNhd ℂ val J
  near : ∀ y ∈ J,‖val y-(rate:ℂ)‖ ≤ rate/20

namespace Carrier
variable (D : Carrier J)

def arg (t : Fin (n+1)) (w : Point n Y) := D.val w.2*w.1 t

theorem lower {y : Y} (hy : y ∈ J) : D.rate/2 ≤ ‖D.val y‖ := by
  have he := norm_sub_norm_le (D.rate:ℂ) (D.val y)
  rw [Complex.norm_real,Real.norm_of_nonneg D.pos.le,norm_sub_rev] at he
  linarith [D.near _ hy,D.pos]

theorem ne {y : Y} (hy : y ∈ J) : D.val y ≠ 0 := norm_pos_iff.mp ((half_pos D.pos).trans_le (D.lower hy))

variable {b : ℝ} (h : T.Inputs bg J K ord)
include h

theorem size (hi : t ≤ i) : Tendsto (fun x => ‖T.eval ord (D.arg t) x‖) (T.points 0 (T.zone i)) atTop := by
  apply tendsto_atTop_mono' _ _ (((T.re_large t 0).mono_left (T.zone_le hi 0)).const_mul_atTop (half_pos D.pos))
  filter_upwards [(h.band.higher (Fin.zero_le i)).mem] with x hx
  change _ ≤ ‖D.val (ord x)*T.Z t x‖
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (Complex.abs_re_le_norm _)) (half_pos D.pos).le).trans
    (mul_le_mul_of_nonneg_right (D.lower (h.subset hx)) (norm_nonneg _))

theorem sector (hi : t ≤ i) : ∀ᶠ x in T.points 0 (T.zone i),
    T.eval ord (D.arg t) x ∈ (half (T.tag x) b).region := by
  have hu := ((T.re_large t 0).mono_left (T.zone_le hi 0)).const_mul_atTop D.pos
  filter_upwards [(h.band.higher (Fin.zero_le i)).mem,hu.eventually_gt_atTop (4*max 1 b),
    (T.sign_eq t 0).filter_mono (T.zone_le hi 0)] with x hx hu hs
  let z := (D.rate:ℂ)*T.Z t x
  have hr : z.re = D.rate*T.re t x := by simp [z,Complex.mul_re,Moving.re]
  have he : 0 ≤ Interior.Contour.im (T.tag x) z := by
    rw [show T.tag x = _ from hs,show z = _*_ from rfl,Interior.Contour.im_mul]
    exact mul_nonneg D.pos.le (Interior.Contour.sign_im _)
  refine Interior.Contour.sector_of_near (by linarith [le_max_left 1 b] : 0 ≤ z.re) he ?_
    (by linarith [le_abs_self z.re,Complex.abs_re_le_norm z])
  change ‖D.val (ord x)*T.Z t x - (D.rate:ℂ)*T.Z t x‖ ≤ ‖(D.rate:ℂ)*T.Z t x‖/20
  rw [← sub_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg D.pos.le]
  linarith only [mul_le_mul_of_nonneg_right (D.near _ (h.subset hx)) (norm_nonneg (T.Z t x))]

theorem hol (hi : t ≤ i) : ∀ᶠ x in T.points 0 (T.zone i), AnalyticAt ℂ (T.loose (D.arg t) x.1) (x.2,ord x) := by
  filter_upwards [(h.band.higher (Fin.zero_le i)).mem,(T.Z_hol hi 0).filter_mono (T.sectors 0 i)] with x hx hv
  exact ((D.analytic _ (h.subset hx)).comp_of_eq analyticAt_snd rfl).mul (hv.comp_of_eq analyticAt_fst rfl)

end Carrier
end Canvas
end Hilbert16.Flags.Layout

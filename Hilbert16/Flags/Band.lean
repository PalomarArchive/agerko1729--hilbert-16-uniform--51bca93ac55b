module

public import Hilbert16.Flags.SideInterval
public import Hilbert16.CauchyGreen.Band

@[expose] public section

/-!
# Bridge to the holomorphic adjustments

On the outer strip the functions need only be smooth and
real-symmetric. The inner open set of holomorphy of the two
adjustments must contain the indicated small enlargement of
the buffered domain.
-/

open Filter Function Set Complex
open scoped Topology ComplexConjugate

noncomputable section

namespace Hilbert16.Flags

theorem point_mk (u v : ℝ) : point u v = ⟨u,v⟩ := Complex.ext (point_re ..) (point_im ..)

def envelope (b : ℝ) (d : ℝ → ℝ) := {s : ℂ | b-1 < s.re ∧ |s.im| < 2/d s.re}

def level (L : ℂ → ℂ) (u : ℝ) := sideHeight (fun t => (L (point u t)).re)
def thickness (W : ℝ → ℝ) (u : ℝ) := 8 / W u
def steepness (W : ℝ → ℝ) (u : ℝ) := W u / 4

structure BandGeometry (b : ℝ) (d W : ℝ → ℝ) (f L : ℂ → ℂ) (n : ℕ) : Prop where
  continuous : ∀ u, b-1 < u → ContinuousAt d u
  rate : ∀ u, b-1 < u → 4 ≤ d u
  segment : ∀ u, b ≤ u → SideInterval (fun v => (f (point u v)).im)
    (fun v => (L (point u v)).re) (d u) (W u)
  hf : ∀ z ∈ envelope b d, ContDiffAt ℝ n f z
  hL : ∀ z ∈ envelope b d, ContDiffAt ℝ n L z
  sym : ∀ z ∈ envelope b d, f (conj z) = conj (f z) ∧ L (conj z) = conj (L z)
  large : ∀ z ∈ envelope b d, 4 ≤ Real.exp (f z).re
  upper : ∀ z ∈ envelope b d, |(f z).im| ≤ Real.pi/2 → (L z).re ≤ Real.exp (f z).re
  escape : Maximum.Escapes (envelope b d) f

namespace BandGeometry

variable {b : ℝ} {d W : ℝ → ℝ} {f L : ℂ → ℂ} {n : ℕ} {O D : Set ℂ} {δ : ℝ}
  (h : BandGeometry b d W f L n)
include h

theorem env_open : IsOpen (envelope b d) := by
  refine isOpen_iff_mem_nhds.mpr fun s hs => ?_
  have hc : ContinuousAt (fun z : ℂ => 2/d z.re) s :=
    continuousAt_const.div ((h.continuous _ hs.1).comp continuous_re.continuousAt)
      (by linarith [h.rate _ hs.1])
  exact (continuous_re.continuousAt.eventually (lt_mem_nhds hs.1)).and
    (continuous_im.abs.continuousAt.eventually_lt hc hs.2)

omit h in
theorem env_sym : ∀ z ∈ envelope b d, conjCLE z ∈ envelope b d := by
  intro z hz; simpa [envelope] using hz

theorem env_width : ∀ z ∈ envelope b d, |z.im| < 1/2 := by
  intro z hz
  have hd := h.rate _ hz.1
  exact hz.2.trans_le ((div_le_iff₀ (by linarith)).mpr (by linarith))

theorem thick_sector {s : ℂ} (hs : s ∈ CauchyGreen.closedTube b (level L + thickness W)) :
    s ∈ envelope b d ∧ |(f s).im| ≤ Real.pi/2 ∧ (0 ≤ s.im → 0 ≤ (f s).im) := by
  have hg := h.segment _ hs.1
  have hh : |s.im| < rightHeight (fun t => (f (point s.re t)).im) := hs.2.trans_lt hg.clearance.2
  have hd := hh.trans hg.good_right.2.2.2
  have he : s ∈ envelope b d := ⟨by linarith [hs.1],hd⟩
  have hm : |s.im| ∈ Icc 0 (2/d s.re) := ⟨abs_nonneg _,hd.le⟩
  have hpos := hg.turn.angle_nonneg hm
  have hupper := (hg.turn.compare rightAngle_mem hm).1.mpr hh.le
  change 0 ≤ (f (point s.re |s.im|)).im at hpos
  change (f (point s.re |s.im|)).im ≤ Real.pi/2 at hupper
  by_cases hi : 0 ≤ s.im
  · rw [abs_of_nonneg hi,point_re_im] at hpos hupper
    exact ⟨he,(abs_of_nonneg hpos).trans_le hupper,fun _ => hpos⟩
  rw [abs_of_neg (not_le.mp hi),point_neg,point_re_im,(h.sym s he).1,conj_im] at hpos hupper
  exact ⟨he,(abs_of_nonpos (neg_nonneg.mp hpos)).trans_le hupper,fun hh => (hi hh).elim⟩

theorem widen (hδ : δ ≤ 1/4) :
    CauchyGreen.widened b (level L) (steepness W) δ ⊆
      CauchyGreen.closedTube b (level L + thickness W) := by
  rintro z ⟨hu,hv⟩
  have hw : 0 < W z.re := by linarith [(h.segment _ hu).velocity]
  have hh : δ / steepness W z.re ≤ thickness W z.re := by
    unfold steepness thickness
    rw [div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith) hw.le
  exact ⟨hu,hv.trans (add_le_add_right hh _)⟩

omit h in
theorem vertical_eq (u : ℝ) : (fun t => (L (point u t)).re) = CauchyGreen.vertical L u :=
  funext fun _ => by rw [point_mk]; rfl

/-- Supply the adjustments on any nested open sets with this buffer. -/
def band (hn : 1 ≤ n) (ho : IsOpen O) (hd : IsOpen D) (hdo : D ⊆ O)
    (hoe : O ⊆ envelope b d) (hos : ∀ z ∈ O, conjCLE z ∈ O)
    (hbuf : CauchyGreen.closedTube b (level L + thickness W) ⊆ D)
    (hδ : δ ∈ Icc 0 (1/4))
    (P : CauchyGreen.Adjustment O D n (Complex.exp ∘ f) δ)
    (Q : CauchyGreen.Adjustment O D n L δ) : CauchyGreen.Band where
  O := O
  D := D
  outerOpen := ho
  innerOpen := hd
  inner := hdo
  reflect := hos
  b := b
  w := 1
  width := zero_le_one
  strip := fun z hz => h.env_width z (hoe hz)
  f := f
  L := L
  order := n
  order_pos := hn
  hf := fun z hz => (h.hf z (hoe hz)).contDiffWithinAt
  hL := fun z hz => (h.hL z (hoe hz)).contDiffWithinAt
  f_conj := fun z hz => (h.sym z (hoe hz)).1
  δ := δ
  δ_nonneg := hδ.1
  δ_small := hδ.2
  scale := P
  side := Q
  large := fun z hz => le_trans (by linarith [hδ.2]) (h.large z (hoe hz))
  v := level L
  r := thickness W
  m := steepness W
  buffer := hbuf
  radius := by
    intro u hu
    have hg := h.segment u hu
    have hw : 0 < W u := by linarith [hg.velocity]
    exact ⟨div_pos (by norm_num) hw,sub_nonneg.mp (hg.good_right.1.trans hg.clearance.1).le⟩
  margin := by
    intro u hu
    have hg := (h.segment u hu).velocity
    have hw : 0 < W u := by linarith
    unfold steepness thickness
    rw [show W u / 4 * (8 / W u) = 2 by field_simp; ring]
    exact ⟨by linarith [hδ.2],by linarith [hδ.2]⟩
  zero := by
    intro u hu
    rw [← vertical_eq]
    exact (h.segment u hu).toSideSegment.graph.2
  slope := by
    intro u hu t ht
    have hg := h.segment u hu
    have hlo := hg.clearance.1.trans ht.1
    have hhi := ht.2.trans (hg.clearance.2.trans hg.good_right.2.2.2)
    have ht0 := hg.good_right.1.trans hlo
    have hm : (⟨u,t⟩ : ℂ) ∈ envelope b d := ⟨by linarith,(abs_of_pos ht0).trans_lt hhi⟩
    have hs := (CauchyGreen.vertical_derivative
      ((h.hL _ hm).differentiableAt (by exact_mod_cast Nat.ne_of_gt hn))).deriv
    rw [← vertical_eq] at hs
    rw [← hs,steepness,← neg_div]
    exact hg.slowest t ⟨hlo.le,hhi.le⟩
  below := by
    intro u hu t ht ht'
    rw [← vertical_eq]
    exact (by linarith [hδ.2] : δ < 2).trans_le ((h.segment u hu).below_margin ht ht'.le)
  above := by
    intro u hu t ht hO
    rw [← vertical_eq]
    exact ((h.segment u hu).above_margin ht.le ((le_abs_self _).trans (hoe hO).2.le)).trans_lt
      (by linarith [hδ.2])
  escape := h.escape.mono fun _ hz => (h.thick_sector (h.widen hδ.2 hz)).1
  angle := fun _ hz => (h.thick_sector (h.widen hδ.2 hz)).2.1.trans (by linarith [Real.pi_pos])
  upper := fun _ hz hi => le_trans (by linarith [Real.pi_pos]) ((h.thick_sector (h.widen hδ.2 hz)).2.2 hi)
  lowerZ := by
    intro z hz
    have hp := Real.cos_nonneg_of_mem_Icc (abs_le.mp (h.thick_sector (h.widen hδ.2 hz)).2.1)
    rw [Complex.exp_re]
    exact le_trans (by norm_num) (mul_nonneg (Real.exp_pos _).le hp)
  upperL := by
    intro z hz
    obtain ⟨he,hp,_⟩ := h.thick_sector (h.widen hδ.2 hz)
    exact (h.upper z he hp).trans (by linarith [Real.exp_pos (f z).re])

def holomorphic (hn : 1 ≤ n)
    (hf : DifferentiableOn ℂ f (envelope b d)) (hL : DifferentiableOn ℂ L (envelope b d)) :
    CauchyGreen.Band :=
  h.band hn h.env_open h.env_open Subset.rfl Subset.rfl env_sym
    (fun _ hs => (h.thick_sector hs).1) (δ := 0) ⟨le_rfl,by norm_num⟩
    (CauchyGreen.Adjustment.ofHolomorphic le_rfl hf.cexp (fun z hz => by
      change Complex.exp (f (conj z)) = conj (Complex.exp (f z))
      rw [(h.sym z hz).1,exp_conj]))
    (CauchyGreen.Adjustment.ofHolomorphic le_rfl hL fun z hz => (h.sym z hz).2)

end BandGeometry
end Hilbert16.Flags

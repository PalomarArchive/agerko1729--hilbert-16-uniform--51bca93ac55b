module

public import Hilbert16.Flags.Estimates

@[expose] public section

/-!
# Buffers and nesting on the closed domain

The closed domain of a larger scale is strictly inside the
good contour of any smaller scale. The ordering estimate also
applies on this closure.
-/

open Filter Set Function Complex
open scoped Topology

noncomputable section

namespace Hilbert16.Flags.Layout

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
  {i j k : Fin (n+1)} {C A ε : ℝ} (B M U : ℝ)

def scaleRe (a : α) (b : Fin (n+1) → ℂ → ℂ) (i : Fin (n+1)) (z : ℂ) :=
  (Complex.exp (L.path a b i z)).re

def realMargin (a : α) (b : Fin (n+1) → ℂ → ℂ) (i : Fin (n+1)) (U u : ℝ) :=
  Real.exp (L.realPath a b i u) / (4*(2*L.realPath a b i u)^(U+1))

theorem packets_sector {P : α → (Fin (n+1) → ℂ → ℂ) → ℂ → Prop}
    (hp : let R := L.forward (B+1) M
      ∀ᶠ p in R.sector (R.strip i C) i, P p.1.1 p.1.2.1.val (point p.1.2.2.val p.2)) :
    ∀ᶠ a in l, ∀ b, L.Holo (B+1) M b → ∀ z ∈ L.angularStrip a b i B C,
      |(L.path a b i z).im| ≤ Real.pi/2 → P a b z := by
  filter_upwards [L.packets_iff.mp (slab_iff.mp (eventually_inf_principal.mp hp))]
    with a ha b hb z hz ht
  have hu : -(B+1) ≤ z.re := by linarith [hz.1]
  have ht' : |(L.path a b i (point z.re z.im)).im| ≤ Real.pi/2 := by simpa using ht
  have hh := ha b hb z.re hu z.im hz.2 ht'
  change P a b (point z.re z.im) at hh
  rwa [point_re_im] at hh

variable {L B}

theorem Geometry.below_contour {a : α} {b : Fin (n+1) → ℂ → ℂ} {K : ℝ}
    (h : L.Geometry a b i B C A K ε) {z : ℂ} (hz : z ∈ L.angularStrip a b i B C)
    (ht : |(L.path a b i z).im| ≤ Real.pi/2)
    (hp : ε < L.rate a b i z.re * Real.cos (L.path a b i z).im) :
    z ∈ region B (L.goodLevel a b i ε) := by
  have hh := h.at_height hz.1
  have hgood := goodAngle_mem hh.epsilon hh.large
  have hc := (hh.turn.compare hgood ⟨abs_nonneg _,hz.2⟩).2
  rw [h.phase_even hz.1 hz.2,phase,point_re_im] at hc
  refine ⟨hz.1,hc.mp (lt_of_not_ge fun he => ?_)⟩
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi hgood.1.le (ht.trans (half_le_self Real.pi_pos.le)) he
  rw [Real.cos_abs] at hcos
  exact hp.not_ge ((mul_le_mul_of_nonneg_left hcos hh.turn.rate.le).trans_eq
    (goodAngle_bounds hh.epsilon hh.large).2.2)

variable (L B) [l.NeBot]

theorem domain_buffer (hc : Real.pi/2 < C) (ha : 0 ≤ A) (i : Fin (n+1)) :
    ∀ᶠ a in l, ∀ b, L.Holo (B+1) M b → ∀ K ∈ Icc 2 U,
      ∀ s ∈ closure (L.domain a b i B C A K), 0 < L.realMargin a b i U s.re ∧
        A*(∑ j ∈ Finset.Iio i, L.scaleRe a b j s) + L.realMargin a b i U s.re ≤ L.scaleRe a b i s ∧
        ∀ j < i, Real.exp (L.realPath a b j s.re) / (L.realPath a b j s.re)^2 ≤ L.scaleRe a b j s := by
  let R := L.forward (B+1) M
  let w := R.strip i C
  have h := L.forward_smooth (B+1) M
  have hw := h.width C i
  have hb := L.forward_controlled hw
  have hl : ∀ᶠ p in R.sector w i, ∀ j < i, R.Z j p.1 / (R.F j p.1)^2 ≤ R.realZ j p := by
    refine eventually_all.mpr fun j => ?_
    by_cases hj : j < i
    · exact (h.later_buffer hj hw hb).mono fun _ he _ => he
    exact Eventually.of_forall fun _ hh => (hj hh).elim
  let P := fun a b s => ∀ K ∈ Icc 2 U, 0 ≤ (L.sideFn a b i A K s).re →
    0 < L.realMargin a b i U s.re ∧
    A*(∑ j ∈ Finset.Iio i, L.scaleRe a b j s) + L.realMargin a b i U s.re ≤ L.scaleRe a b i s ∧
    ∀ j < i, Real.exp (L.realPath a b j s.re) / (L.realPath a b j s.re)^2 ≤ L.scaleRe a b j s
  have hp : ∀ᶠ p in R.sector w i, P p.1.1 p.1.2.1.val (point p.1.2.2.val p.2) := by
    filter_upwards [h.side_buffer hw hb A U,h.correction_buffer hw hb U,hl] with p hs hc hl
    simp only [P,point_re]
    exact fun K hk he => ⟨(hc K hk).1,hs K hk he,hl⟩
  filter_upwards [L.holomorphic_geometry i B M U hc ha one_pos,L.packets_sector B M hp]
    with a hg hp b hb K hk s hs
  have h := hg b hb K hk
  obtain ⟨h1,h2,h3⟩ := h.closed_sector (h.closure_subset hs)
  exact hp b hb s h1 h2.le K hk h3

theorem domain_order (hc : Real.pi/2 < C) (ha : 0 ≤ A) (he : 0 < ε) (hj : j < i) (hk : k < j) :
    ∀ᶠ a in l, ∀ b, L.Holo (B+1) M b → ∀ K ∈ Icc 2 U,
      ∀ s ∈ closure (L.domain a b i B C A K), L.scaleRe a b k s ≤ ε * L.scaleRe a b j s := by
  let R := L.forward (B+1) M
  let w := R.strip i C
  have h := L.forward_smooth (B+1) M
  have hw := h.width C i
  have hb := L.forward_controlled hw
  let P := fun a b s => L.scaleRe a b k s ≤ ε * L.scaleRe a b j s
  have hp : ∀ᶠ p in R.sector w i, P p.1.1 p.1.2.1.val (point p.1.2.2.val p.2) := by
    filter_upwards [(h.later_order hj hk hw hb).bound he,h.later_nonneg hw hb] with p hp hh
    rw [Real.norm_of_nonneg (hh _ hj)] at hp
    exact le_of_abs_le hp
  filter_upwards [L.holomorphic_geometry i B M U hc ha one_pos,L.packets_sector B M hp]
    with a hg hp b hb K hk s hs
  have h := hg b hb K hk
  obtain ⟨h1,h2,_⟩ := h.closed_sector (h.closure_subset hs)
  exact hp b hb s h1 h2.le

theorem domain_nesting (hc : Real.pi/2 < C) (ha : 0 ≤ A) (he : 0 < ε) (hj : j < i) :
    ∀ᶠ a in l, ∀ b, L.Holo (B+1) M b → ∀ K ∈ Icc 2 U,
      closure (L.domain a b i B C A K) ⊆ region B (L.goodLevel a b j ε) := by
  let R := L.forward (B+1) M
  let w := R.strip i C
  have h := L.forward_smooth (B+1) M
  have hw := h.width C i
  have hb := L.forward_controlled hw
  let P := fun a b s => |(L.path a b j s).im| ≤ Real.pi/2 ∧
    ε < L.rate a b j s.re * Real.cos (L.path a b j s).im ∧ L.rate a b j s.re ≤ L.rate a b i s.re
  have hp : ∀ᶠ p in R.sector w i, P p.1.1 p.1.2.1.val (point p.1.2.2.val p.2) := by
    filter_upwards [R.in_sector.filter_mono (h.sector_le hj hw hb),
      (h.nesting hj hw hb).eventually_gt_atTop ε,R.sector_fst.eventually (h.rate_order hj.le)]
      with p hi he hd
    simp only [P,point_re]
    exact ⟨hi,he,hd⟩
  filter_upwards [L.holomorphic_geometry i B M U hc ha one_pos,L.holomorphic_geometry j B M U hc ha he,
    L.packets_sector B M hp] with a hi hj hp b hb K hk s hs
  have hi := hi b hb K hk
  have hj := hj b hb K hk
  obtain ⟨h1,h2,_⟩ := hi.closed_sector (hi.closure_subset hs)
  obtain ⟨ht,he,hd⟩ := hp b hb s h1 h2.le
  have hstrip : s ∈ L.angularStrip a b j B C :=
    ⟨h1.1,h1.2.trans (div_le_div_of_nonneg_left ((half_pos Real.pi_pos).trans hc).le
      (hj.at_height h1.1).turn.rate hd)⟩
  exact hj.below_contour hstrip ht he

end Hilbert16.Flags.Layout

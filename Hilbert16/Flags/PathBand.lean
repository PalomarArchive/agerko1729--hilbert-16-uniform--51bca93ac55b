module

public import Hilbert16.Flags.Band

@[expose] public section

/-!
# Bands for the paths of Construction 4.15

For holomorphic backgrounds no adjustment is needed. The geometric
data are also separated from the choice of adjustment, so that the
same path bounds can be used with any pair of sufficiently small
adjustments on a buffered open subdomain.
-/

open Filter Asymptotics Function Set Complex
open scoped Topology ComplexConjugate

noncomputable section

namespace Hilbert16.Flags.Layout

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
  (a : α) (b : Fin (n+1) → ℂ → ℂ) (i : Fin (n+1)) (B M A K U : ℝ)

abbrev velocity (u : ℝ) := Real.exp (L.realPath a b i u) * L.rate a b i u

abbrev pathBandGeometry (m : ℕ) :=
  BandGeometry (-B) (L.rate a b i) (L.velocity a b i) (L.path a b i) (L.sideFn a b i A K) m

variable {L a b i B A K}

theorem Geometry.env_strip (h : L.Geometry a b i B 2 A K 1) {s : ℂ}
    (hs : s ∈ envelope (-B) (L.rate a b i)) :
    AnalyticAt ℂ (L.path a b i) s ∧ AnalyticAt ℂ (L.sideFn a b i A K) s ∧
      L.path a b i (conj s) = conj (L.path a b i s) ∧
      L.sideFn a b i A K (conj s) = conj (L.sideFn a b i A K s) := by
  have hu : -(B+1) ≤ s.re := by linarith [hs.1]
  have hp := h.strip _ hu _ hs.2.le
  have hb := h.symmetric _ hu _ hs.2.le
  rw [point_re_im] at hp hb
  exact ⟨hp.2 i le_rfl,L.sideFn_analytic hp.2 hp.1 A K,L.path_conj a hb i,
    L.sideFn_conj a hb hp.1 A K⟩

theorem Geometry.band_geometry (h : L.Geometry a b i B 2 A K 1)
    (hg : Tendsto (L.realPath a b i) atTop atTop)
    (hseg : ∀ u, -B ≤ u → SideInterval (L.phase a b i u) (L.sideRe a b i A K u)
      (L.rate a b i u) (L.velocity a b i u))
    (hsize : ∀ s ∈ envelope (-B) (L.rate a b i), 4 ≤ (L.path a b i s).re ∧
      L.realPath a b i s.re - 1 ≤ (L.path a b i s).re)
    (hupper : ∀ s ∈ envelope (-B) (L.rate a b i), |(L.path a b i s).im| ≤ Real.pi/2 →
      (L.sideFn a b i A K s).re ≤ Real.exp (L.path a b i s).re) (m : ℕ) :
    L.pathBandGeometry a b i B A K m := by
  have hrate (u : ℝ) (hu : -B-1 < u) : 4 ≤ L.rate a b i u := by
    simpa only [mul_one] using (h.segment u (by linarith)).large
  refine ⟨?_,hrate,hseg,?_,?_,?_,?_,hupper,?_⟩
  · intro u hu
    have hu' : -(B+1) ≤ u := by linarith
    have hwidth : |(0:ℝ)| ≤ 2/L.rate a b i u := by
      rw [abs_zero]; exact (div_pos two_pos (h.segment u hu').turn.rate).le
    have ha := (h.strip u hu' 0 hwidth).2 i le_rfl
    rw [point_zero] at ha
    exact (analytic_re_real ha).deriv.continuousAt
  · exact fun s hs => ((h.env_strip hs).1.restrictScalars (𝕜 := ℝ)).contDiffAt
  · exact fun s hs => ((h.env_strip hs).2.1.restrictScalars (𝕜 := ℝ)).contDiffAt
  · exact fun s hs => (h.env_strip hs).2.2
  · intro s hs
    linarith [(hsize s hs).1,Real.add_one_le_exp (L.path a b i s).re]
  intro t
  obtain ⟨T,hT⟩ := eventually_atTop.1 (hg.eventually_ge_atTop (t+1))
  exact ⟨T,fun s hs hR => by linarith [(hsize s hs).2,hT _ hR]⟩

variable (L i B)

/-- The flag paths satisfy all geometric hypotheses of the two
maximum principles, independently of the holomorphic adjustments. -/
theorem forward_band_geometry [l.NeBot] (ha : 0 ≤ A) :
    ∀ᶠ a in l, ∀ b, L.Holo (B+1) M b → ∀ K ∈ Icc 2 U, ∀ m : ℕ, L.pathBandGeometry a b i B A K m := by
  let R := L.forward (B+1) M
  let w := R.strip i 2
  have h := L.forward_smooth (B+1) M
  have hw := h.width 2 i
  have hb := L.forward_controlled hw
  have hc : Real.pi/2 < 2 := by linarith [Real.pi_lt_four]
  have hseg := L.packets_iff.mp (h.side_interval hb ha U)
  have he := (h.angular i hw hb).value
  have hsize := L.packets_iff.mp (slab_iff.mp ((he.norm_bounds (R.grows i).1 hw 4).and
    ((he.real_error hw).eventually (lt_mem_nhds neg_one_lt_zero))))
  have hu : ∀ᶠ p in R.sector w i, ∀ K ∈ Icc 2 U,
      (sample (R.side i A K) p).re ≤ Real.exp (sample (R.P i) p).re := by
    filter_upwards [h.later_sum_nonneg hw hb,h.correction_buffer hw hb U] with p hl hc K hk
    have hm := (hc K hk).1.le.trans (hc K hk).2
    have he : R.realZ i p ≤ Real.exp (sample (R.P i) p).re := by
      rw [R.realZ_eq]
      exact (mul_le_of_le_one_right (norm_nonneg _) (Real.cos_le_one _)).trans_eq (Complex.norm_exp _)
    rw [R.side_re,R.later_re]
    exact ((sub_le_self _ hm).trans (sub_le_self _ (mul_nonneg ha hl))).trans he
  have hupper := L.packets_iff.mp (slab_iff.mp (eventually_inf_principal.mp hu))
  filter_upwards [L.holomorphic_geometry i B M U hc ha one_pos,L.fixed_growth (B+1) M,
    hseg,hsize,hupper] with a hg hgrow hseg hsize hupper b hb K hk m
  refine (hg b hb K hk).band_geometry (hgrow b hb i).1
    (fun u hu => hseg b hb u (by linarith) K hk) ?_ ?_ m
  · intro s hs
    have hu : -(B+1) ≤ s.re := by linarith [hs.1]
    have he := hsize b hb s.re hu s.im hs.2.le
    have h1 : 4 ≤ (L.path a b i (point s.re s.im)).re := he.1.1
    have h2 : -1 < (L.path a b i (point s.re s.im)).re - L.realPath a b i s.re := he.2
    rw [point_re_im] at h1 h2
    exact ⟨h1,by linarith⟩
  intro s hs hp
  have hu : -(B+1) ≤ s.re := by linarith [hs.1]
  have hp' : |(L.path a b i (point s.re s.im)).im| ≤ Real.pi/2 := by simpa using hp
  have hh := hupper b hb s.re hu s.im hs.2.le hp' K hk
  change (L.sideFn a b i A K (point s.re s.im)).re ≤ Real.exp (L.path a b i (point s.re s.im)).re at hh
  rwa [point_re_im] at hh

theorem holomorphic_band [l.NeBot] (ha : 0 ≤ A) (m : ℕ) (hm : 1 ≤ m) :
    ∀ᶠ a in l, ∀ b, L.Holo (B+1) M b → ∀ K ∈ Icc 2 U,
      ∃ P : CauchyGreen.Band, P.f = L.path a b i ∧ P.L = L.sideFn a b i A K ∧
        P.O = envelope (-B) (L.rate a b i) ∧ P.D = P.O ∧ P.order = m ∧ P.b = -B ∧ P.δ = 0 ∧
        P.v = L.sideLevel a b i A K ∧ P.m = steepness (L.velocity a b i) ∧
        ∀ z ∈ P.W, -B ≤ z.re ∧ |z.im| ≤ 2/L.rate a b i z.re ∧ |(P.f z).im| ≤ Real.pi/2 := by
  have hc : Real.pi/2 < 2 := by linarith [Real.pi_lt_four]
  filter_upwards [L.holomorphic_geometry i B M U hc ha one_pos,L.forward_band_geometry i B M U ha]
    with a hg hb b htest K hk
  have hg := hg b htest K hk
  have hb := hb b htest K hk m
  let P := hb.holomorphic hm (fun z hz => (hg.env_strip hz).1.differentiableAt.differentiableWithinAt)
    (fun z hz => (hg.env_strip hz).2.1.differentiableAt.differentiableWithinAt)
  refine ⟨P,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun z hz => ?_⟩
  obtain ⟨he,hp,_⟩ := hb.thick_sector (hb.widen (δ := 0) (by norm_num) hz)
  exact ⟨hz.1,he.2.le,hp⟩

end Hilbert16.Flags.Layout

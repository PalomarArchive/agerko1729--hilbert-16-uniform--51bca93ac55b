module

public import Hilbert16.Flags.Journey.Estimates
public import Hilbert16.Flags.PathBand
public import Hilbert16.Passage.Paths

@[expose] public section

/-! Bands and slabs at variable starting height. -/

noncomputable section
open Function Filter Set Topology Asymptotics Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Horizon
variable {α β γ : Type*} {l : Filter α} [l.NeBot] {s₀ : Filter β} {q : Filter γ}
  {f : Frame α} {n : ℕ} {L : Layout f l n} (E : L.Horizon s₀) {i j r : Fin (n+1)}
  {C A W ε : ℝ}

theorem fixed_growth (M : ℝ) :
    ∀ᶠ x in s₀, let a := E.a x; let B := E.B x; ∀ b, L.Holo B M b → ∀ i,
      Tendsto (L.realPath a b i) atTop atTop ∧ Tendsto (L.rate a b i) atTop atTop ∧
        ∀ j < i, Tendsto (L.realPath a b i - L.realPath a b j) atTop atTop := by
  filter_upwards [E.forward_rates M] with x ha a B b hb i
  have hi := fun u hu => (ha b hb u hu i).1
  exact ⟨PointRate.grows hi,PointRate.rate_grows hi,
    fun j hj => PointRate.grows (fun u hu => (ha b hb u hu i).2 j hj)⟩

theorem holomorphic_geometry (i : Fin (n+1)) (M U : ℝ)
    (hc : Real.pi/2 < C) (ha : 0 ≤ A) (he : 0 < ε) :
    ∀ᶠ x in s₀, let a := E.a x; let B := E.B x; ∀ b, L.Holo (B+1) M b → ∀ K ∈ Icc 2 U, L.Geometry a b i B C A K ε := by
  filter_upwards [(E.bump 1).holomorphic_strip M C i, (E.bump 1).holomorphic_sides M hc ha he U i]
    with x hstrip hside a B b hb K hk
  exact ⟨fun u hu => hside b hb u hu K hk,
    fun u hu v hv => (hstrip b hb u hu v hv).2,
    fun u hu v hv => hb.symmetric _ (hstrip b hb u hu v hv).1⟩

theorem forward_band_geometry (i : Fin (n+1)) (M U : ℝ) (ha : 0 ≤ A) :
    ∀ᶠ x in s₀, let a := E.a x; let B := E.B x; ∀ b, L.Holo (B+1) M b → ∀ K ∈ Icc 2 U, ∀ m : ℕ, L.pathBandGeometry a b i B A K m := by
  let R := (E.bump 1).forward M
  let w := R.strip i 2
  have h := (E.bump 1).forward_smooth M
  have hw := h.width 2 i
  have hb := (E.bump 1).forward_controlled hw
  have hc : Real.pi/2 < 2 := by linarith [Real.pi_lt_four]
  have hseg := (E.bump 1).packets_iff.mp (h.side_interval hb ha U)
  have he := (h.angular i hw hb).value
  have hsize := (E.bump 1).packets_iff.mp (slab_iff.mp ((he.norm_bounds (R.grows i).1 hw 4).and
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
  have hupper := (E.bump 1).packets_iff.mp (slab_iff.mp (eventually_inf_principal.mp hu))
  filter_upwards [E.holomorphic_geometry i M U hc ha one_pos,(E.bump 1).fixed_growth M,
    hseg,hsize,hupper] with x hg hgrow hseg hsize hupper a B b hb K hk m
  refine (hg b hb K hk).band_geometry (hgrow b hb i).1
    (fun u hu => hseg b hb u (by change -(B+1) ≤ u; linarith) K hk) ?_ ?_ m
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

theorem holomorphic_band (i : Fin (n+1)) (M U : ℝ) (ha : 0 ≤ A) (m : ℕ) (hm : 1 ≤ m) :
    ∀ᶠ x in s₀, let a := E.a x; let B := E.B x; ∀ b, L.Holo (B+1) M b → ∀ K ∈ Icc 2 U,
      ∃ P : CauchyGreen.Band, P.f = L.path a b i ∧ P.L = L.sideFn a b i A K ∧
        P.O = envelope (-B) (L.rate a b i) ∧ P.D = P.O ∧ P.order = m ∧ P.b = -B ∧ P.δ = 0 ∧
        P.v = L.sideLevel a b i A K ∧ P.m = steepness (L.velocity a b i) ∧
        ∀ z ∈ P.W, -B ≤ z.re ∧ |z.im| ≤ 2/L.rate a b i z.re ∧ |(P.f z).im| ≤ Real.pi/2 := by
  have hc : Real.pi/2 < 2 := by linarith [Real.pi_lt_four]
  filter_upwards [E.holomorphic_geometry i M U hc ha one_pos,E.forward_band_geometry i M U ha]
    with x hg hb a B b htest K hk
  have hg := hg b htest K hk
  have hb := hb b htest K hk m
  let P := hb.holomorphic hm (fun z hz => (hg.env_strip hz).1.differentiableAt.differentiableWithinAt)
    (fun z hz => (hg.env_strip hz).2.1.differentiableAt.differentiableWithinAt)
  refine ⟨P,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun z hz => ?_⟩
  obtain ⟨he,hp,_⟩ := hb.thick_sector (hb.widen (δ := 0) (by norm_num) hz)
  exact ⟨hz.1,he.2.le,hp⟩

lemma forward_slab (Y : ℝ) (i : Fin (n+1)) (hW : 0 < W) :
    ∀ᶠ x in s₀, let a := E.a x; let B := E.B x; ∀ b, L.Holo (B+1) Y b →
      L.SlabData a b i (envelope (-B) (L.rate a b (prev i))) (L.path a b i) (-B) W := by
  obtain ⟨_,_,hs⟩ := (E.bump 1).forward_estimate Y 2 1 (show prev i ≤ prev i from le_rfl)
  obtain ⟨_,_,ht⟩ := (E.bump 1).forward_estimate Y W 1 (show i ≤ i from le_rfl)
  have hw : 0 < (1:ℝ)/(W+1) := by positivity
  filter_upwards [hs 1 one_pos,ht (1/(W+1)) hw,(E.bump 1).forward_rates Y] with x hs ht hd a B b hb
  rw [show (E.bump 1).a x = a from rfl] at hs ht hd
  have hp (j : Fin (n+1)) (z : ℂ) (hz : -B ≤ z.re) : 0 < L.rate a b j z.re := by
    have hh := (hd b hb _ (by linarith : -(B+1) ≤ z.re) j).1
    unfold rate
    linarith [hh.lower,hh.large]
  refine ⟨fun z hz hm => ⟨by linarith,(lt_div_iff₀ (hp _ z hz)).mpr hm⟩,?_,?_⟩
  · intro z hz hm
    have hh := (hs b hb z ⟨by change -(B+1) ≤ z.re; linarith,(le_div_iff₀ (hp _ z hz)).mpr (by linarith)⟩).phase_error
    have h := abs_sub_abs_le_abs_sub (L.path a b (prev i) z).im (z.im * L.rate a b (prev i) z.re)
    rw [abs_mul,abs_of_pos (hp _ _ hz)] at h
    linarith
  intro z hz hm
  have hh := ht b hb z ⟨by change -(B+1) ≤ z.re; linarith,(le_div_iff₀ (hp _ z hz)).mpr hm⟩
  have he : (1:ℝ)/(W+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  refine ⟨hh.analytic.differentiableAt,hh.real_error.trans he,hh.phase_error.trans ?_⟩
  rw [one_div_mul_eq_div,div_le_one (by positivity)]
  linarith

end Hilbert16.Flags.Layout.Horizon



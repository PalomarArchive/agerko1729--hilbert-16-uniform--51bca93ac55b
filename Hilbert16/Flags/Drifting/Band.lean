module

public import Hilbert16.Flags.Drifting.Shape
public import Hilbert16.Flags.OuterBand

@[expose] public section

/-! Uniform control of the sides through the closure of the open
envelope used for Cauchy-Green adjustment. -/

noncomputable section
open Filter Function Set Complex Topology
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) (a : α) (b : Fin (n+1) → ℂ → ℂ)
  (i : Fin (n+1)) (B A K : ℝ)

structure BandScope : Prop where
  shape : L.ShapeGeometry a b i B 2 A K 1
  rate : ∀ u, -(B+1) ≤ u → AnalyticAt ℝ (L.rate a b i) u
  interval : ∀ u, -(B+1) ≤ u → SideInterval (L.phase a b i u) (L.sideRe a b i A K u)
    (L.rate a b i u) (L.velocity a b i u)
  regular : ∀ z ∈ L.angularStrip a b i (B+1) 2,
    ContDiffAt ℝ 2 (L.path a b i) z ∧ ContDiffAt ℝ 2 (L.sideFn a b i A K) z
  symm : ∀ z ∈ L.angularStrip a b i (B+1) 2,
    L.path a b i (conj z) = conj (L.path a b i z) ∧ L.sideFn a b i A K (conj z) = conj (L.sideFn a b i A K z)
  size : ∀ z ∈ L.angularStrip a b i (B+1) 2,
    4 ≤ (L.path a b i z).re ∧ L.realPath a b i z.re - 1 ≤ (L.path a b i z).re
  upper : ∀ z ∈ L.angularStrip a b i (B+1) 2, |(L.path a b i z).im| ≤ Real.pi/2 →
    (L.sideFn a b i A K z).re ≤ Real.exp (L.path a b i z).re
  grows : Tendsto (L.realPath a b i) atTop atTop

variable {A K} (W Y U : ℝ)

theorem drift_scope [l.NeBot] (hW : 2 ≤ W) (ha : 0 ≤ A) :
    ∀ᶠ a in l, ∀ b, L.Drifting a b (B+1) W Y → ∀ K ∈ Icc 2 U,
      L.BandScope a b i B A K := by
  let R := L.driftRay (B+1) W Y
  let w := R.strip i 2
  have h := L.drift_smooth (B+1) W Y
  have hw := h.width 2 i
  have hb := (L.drift_cover (Y := Y) (B := B+1) hW i).controlled i
  have hc : Real.pi/2 < 2 := by linarith [Real.pi_lt_four]
  have hseg := L.driftPackets_iff.mp (h.side_interval hb ha U)
  have he := (h.angular i hw hb).value
  have hsize := L.driftPackets_iff.mp (slab_iff.mp ((he.norm_bounds (R.grows i).1 hw 4).and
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
  have hupper := L.driftPackets_iff.mp (slab_iff.mp (eventually_inf_principal.mp hu))
  filter_upwards [L.drift_shape B W Y hW hc ha one_pos U i,L.drift_rates (B+1) W Y,
    L.drift_slab (B+1) W Y hW i,L.eventually_ready,hseg,hsize,hupper] with a hg hr hs ha hseg hsize hupper b hb K hk
  have hd (z : ℂ) (hz : z ∈ L.angularStrip a b i (B+1) 2) :
      z ∈ L.driftWindow a b (B+1) W ∧ 0 < (L.path a b i z).re ∧
        ∀ j ≤ i, ContDiffAt ℝ 2 (L.path a b j) z := by
    simpa only [point_re_im] using hs b hb _ hz.1 _ hz.2
  refine ⟨hg b hb K hk,fun u hu => hb.rate_seam ha (by linarith) i,fun u hu => hseg b hb u hu K hk,
    ?_,?_,?_,?_,PointRate.grows (fun u hu => (hr b hb u hu i).1)⟩
  · intro z hz
    obtain ⟨_,hp,hh⟩ := hd z hz
    exact ⟨hh i le_rfl,L.sideFn_smooth hh hp A K⟩
  · intro z hz
    obtain ⟨hh,hp,_⟩ := hd z hz
    exact ⟨L.path_conj a (hb.symmetric z hh) i,L.sideFn_conj a (hb.symmetric z hh) hp A K⟩
  · intro s hs
    have he := hsize b hb s.re hs.1 s.im hs.2
    have h1 : 4 ≤ (L.path a b i (point s.re s.im)).re := he.1.1
    have h2 : -1 < (L.path a b i (point s.re s.im)).re - L.realPath a b i s.re := he.2
    rw [point_re_im] at h1 h2
    exact ⟨h1,by linarith⟩
  intro s hs hp
  have hp' : |(L.path a b i (point s.re s.im)).im| ≤ Real.pi/2 := by simpa using hp
  have hh := hupper b hb s.re hs.1 s.im hs.2 hp' K hk
  change (L.sideFn a b i A K (point s.re s.im)).re ≤ Real.exp (L.path a b i (point s.re s.im)).re at hh
  rwa [point_re_im] at hh

variable {L a b i B}
lemma envelope_closed : envelope (-B) (L.rate a b i) ⊆ L.angularStrip a b i (B+1) 2 :=
  fun _ hz => ⟨by linarith [hz.1],hz.2.le⟩

namespace BandScope
variable (h : L.BandScope a b i B A K)
include h

lemma large {u} (hu : -(B+1) ≤ u) : 4 ≤ L.rate a b i u := by
  simpa only [mul_one] using (h.interval u hu).large

lemma geometry {m : ℕ} (hm : m ≤ 2) : L.pathBandGeometry a b i B A K m := by
  refine ⟨fun u hu => (h.rate u (by linarith)).continuousAt,fun u hu => h.large (by linarith),
    fun u hu => h.interval u (by linarith),?_,?_,fun z hz => h.symm z (envelope_closed hz),?_,
    fun z hz => h.upper z (envelope_closed hz),?_⟩
  · exact fun z hz => (h.regular z (envelope_closed hz)).1.of_le (by exact_mod_cast hm)
  · exact fun z hz => (h.regular z (envelope_closed hz)).2.of_le (by exact_mod_cast hm)
  · intro s hs
    linarith [(h.size s (envelope_closed hs)).1,Real.add_one_le_exp (L.path a b i s).re]
  intro t
  obtain ⟨T,hT⟩ := eventually_atTop.1 (h.grows.eventually_ge_atTop (t+1))
  exact ⟨T,fun s hs hR => by linarith [(h.size s (envelope_closed hs)).2,hT _ hR]⟩
end BandScope
end Hilbert16.Flags.Layout

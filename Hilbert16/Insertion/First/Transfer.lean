module

public import Hilbert16.Insertion.First.Close
public import Hilbert16.Insertion.FiniteRatio

@[expose] public section

/-! Transfer bounds from a reconstructed monomial divisor
to the independent width. In the dominant case their ratio
converges to zero, so every lower coefficient vanishes. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion

namespace Vertex.Centre
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) (Y : Vertex K)
namespace Finish
variable {C Y} (T : C.Finish Y) {L : HitFloor}
variable (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
variable {μ : Y.box.Scalar} {c : ℝ}

abbrev normalized (μ : Y.box.Scalar) (j : ℕ) (z : Y.points) := C.C.coeff (A.unpack (T.map z)).1 j / μ z^(m-j)

include d w a in
theorem width_signed : K.Signed Y.chart T.width := by
  have hs : X.available {F} := by rintro _ rfl; exact C.field
  exact .intro Y.graph Y.good (T.program.available d w a hs _ (.inr rfl))

include d w a in
theorem ratio_controlled (hμ : μ ∈ K.algebra Y.chart) (hm : Y.chart.Monomial μ)
    (ht : Tendsto (Y.chart.values (μ/T.width)) atTop (𝓝 c)) :
    JetTest.Controlled Y.box (μ/T.width) := by
  have he := (hm.div T.joint.monomial).slice_limit ht
  have hb := Y.box.bounded_slice (he.abs.eventually (eventually_le_nhds (lt_add_one _)))
  have hs : K.Signed Y.chart (μ/T.width) := by
    rw [div_eq_mul_inv]
    exact .intro Y.graph Y.good ((K.algebra Y.chart).mul_mem hμ (d.inverse (T.width_signed d w a) T.joint.monomial).mem)
  obtain ⟨_,_,hl⟩ := hs.differentiated.bounded hb
  exact (JetTest.Ordinary.of_limits hl).controlled

theorem normalize_eq (hμ : ∀ᶠ z in Y.box.nearby, μ z ≠ 0) (j : ℕ) :
    JetTest.Germ Y.box (T.absCoeff j) (T.normalized μ j * (μ/T.width)^(m-j)) := by
  filter_upwards [Y.box.hits.eventually (eventually_bind.mp hμ)] with i hi
  filter_upwards [hi] with z hz
  change _ / T.width z ^ _ = _ / μ z ^ _ * (μ z / T.width z)^_
  rw [div_pow,div_mul_div_cancel₀ (pow_ne_zero _ hz)]

include d w a in
theorem controlled (hμ : μ ∈ K.algebra Y.chart) (hm : Y.chart.Monomial μ)
    (ht : Tendsto (Y.chart.values (μ/T.width)) atTop (𝓝 c)) {j}
    (hj : JetTest.Controlled Y.box (T.normalized μ j)) : JetTest.Controlled Y.box (T.absCoeff j) := by
  have h := hj.mul ((T.ratio_controlled d w a hμ hm ht).pow (m-j))
  have he := (GraphRules.Signed.intro Y.graph Y.good hμ).nonvanishing hm
  exact ((JetTest.Fixed.of_bound h).congr (T.normalize_eq he j)).toControlled

theorem lower_limit (hμ : ∀ᶠ z in Y.box.nearby, μ z ≠ 0)
    (ht : Tendsto (Y.chart.values (μ/T.width)) atTop (𝓝 0)) {j} (hj : j < m)
    (h : JetTest.Controlled Y.box (T.normalized μ j)) : Tendsto (Y.chart.values (T.absCoeff j)) atTop (𝓝 0) := by
  obtain ⟨M,hM⟩ := h.bound 0 0
  simp only [JetTest.sample_zero] at hM
  have he := ht.pow (m-j)
  rw [zero_pow (by omega)] at he
  have hb := isBoundedUnder_le_mul_tendsto_zero (f := Y.chart.values (T.normalized μ j)) ⟨M,hM⟩ he
  exact hb.congr' ((T.normalize_eq hμ j).mono fun _ hi => hi.eq_of_nhds.symm)

theorem zero_mass (hi : ∀ j < m-1, Tendsto (Y.chart.values (T.absCoeff j)) atTop (𝓝 0)) :
    Tendsto T.mass atTop (𝓝 0) := by
  have he (j : ℕ) (hj : j ∈ Finset.range (m-1)) :
      Tendsto (fun i => T.absCoeff j (Y.box.atHit i) ^ power m j) atTop (𝓝 0) := by
    have hv := Finset.mem_range.mp hj
    have ht := (hi j hv).pow (power m j)
    rwa [zero_pow (power_pos (by omega)).ne'] at ht
  have ht := tendsto_finsetSum _ he
  rw [Finset.sum_const_zero] at ht
  refine ht.congr' ?_
  filter_upwards [T.forward_hits] with i hi
  change Elimination.mass m (quotients m (C.C.coeff (T.forward _).1) (T.size i)) = _
  rw [mass_rescale,hi]
  rfl

def escape (hv : ∀ L : HitFloor, L.Visible (X.chart.values F) → T.Record L)
    (hu : JetTest.Germ Y.box T.ratio (fun _ => c)) (hc : c ≠ 0)
    (hμ : μ ∈ K.algebra Y.chart) (hm : Y.chart.Monomial μ)
    (ht : Tendsto (Y.chart.values (μ/T.width)) atTop (𝓝 0))
    (hi : ∀ j ≤ m, JetTest.Controlled Y.box (T.normalized μ j)) : X.Result F :=
  T.dominant d w a hv hu hc (fun j hj => T.controlled d w a hμ hm ht (hi j hj))
    (T.zero_mass (fun j hj => T.lower_limit ((GraphRules.Signed.intro Y.graph Y.good hμ).nonvanishing hm)
      ht (by omega) (hi j (by omega))))

end Finish
end Vertex.Centre
end Hilbert16.Insertion


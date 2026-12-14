module

public import Hilbert16.Interior.ContourLeg

@[expose] public section

/-! # The strict complex action conditions are open -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour

theorem continuous_im (e : Bool) : Continuous (im e) := by
  cases e
  · exact Complex.continuous_im.neg
  exact Complex.continuous_im

theorem Admissible.near {e : Bool} {C : ℝ} {v : Site} (h : Admissible e C v) :
    ∀ᶠ x in 𝓝 v, Admissible e C x := by
  have hq : ContinuousAt q v := continuousAt_fst
  have hl : ContinuousAt L v := continuousAt_snd.fst
  have hd : ContinuousAt δ v := continuousAt_snd.snd
  have hv := Complex.continuous_re.continuousAt.comp_of_eq hq rfl
  have hu := Complex.continuous_re.continuousAt.comp_of_eq hl rfl
  have hs := hl.norm.log (zero_lt_one.trans (h.inner.trans h.span)).ne'
  have hp : ContinuousAt (fun v => (pivot C v).re) v := by
    simp only [pivot_re]
    exact continuousAt_const.mul hs
  filter_upwards [continuousAt_const.eventually_lt hv h.start,
    (hv.neg.div_const 250).eventually_lt ((continuous_im e).continuousAt.comp_of_eq hq rfl) h.phase,
    (hu.neg.div_const 250).eventually_lt ((continuous_im e).continuousAt.comp_of_eq hl rfl) h.direction,
    continuousAt_const.eventually_lt hq.norm h.inner,hq.norm.eventually_lt hl.norm h.span,
    continuousAt_const.eventually_lt hs h.large,(continuousAt_const.mul hp).eventually_lt hu h.depth,
    hd.norm.eventually_lt continuousAt_const h.small] with x ha hb hc hd he hf hg hh
  exact ⟨h.positive,ha,hb,hc,hd,he,hf,hg,hh⟩

theorem margin_exists {r M : ℝ} (hr : 0 < r) (S U V : ℝ) :
    ∃ d > (0:ℝ), d < r ∧ d*U < r ∧ d*V < r ∧ M*(d*|S|) ≤ 1/2 ∧ d+3*(M*(d*|S|)) < r := by
  have hU : Continuous (fun t : ℝ => t*U) := by fun_prop
  have hV : Continuous (fun t : ℝ => t*V) := by fun_prop
  have hB : Continuous (fun t : ℝ => M*(t*|S|)) := by fun_prop
  have hG : Continuous (fun t : ℝ => t+3*(M*(t*|S|))) := by fun_prop
  have he : ∀ᶠ d : ℝ in 𝓝 0,d < r ∧ d*U < r ∧ d*V < r ∧ M*(d*|S|) ≤ 1/2 ∧ d+3*(M*(d*|S|)) < r := by
    filter_upwards [Iio_mem_nhds hr,(hU.tendsto 0).eventually_lt_const (by simpa using hr : 0*U < r),
      (hV.tendsto 0).eventually_lt_const (by simpa using hr : 0*V < r),
      (hB.tendsto 0).eventually_le_const (by simp : M*(0*|S|)<1/2),
      (hG.tendsto 0).eventually_lt_const (by simpa using hr : 0+3*(M*(0*|S|)) < r)] with d ha hb hc hd he
    exact ⟨ha,hb,hc,hd,he⟩
  exact ((show ∀ᶠ d : ℝ in 𝓝[>] 0,0 < d from self_mem_nhdsWithin).and (he.filter_mono nhdsWithin_le_nhds)).exists

end Hilbert16.Interior.Contour


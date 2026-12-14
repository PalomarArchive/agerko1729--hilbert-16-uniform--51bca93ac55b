module

public import Hilbert16.Realization.Zones
public import Hilbert16.Gluing.Interpolation
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section

/-! A smooth interpolation at a good contour. The closed-tube
restriction excludes subsequent turns of the phase. -/

noncomputable section

namespace Hilbert16.Flags.Layout.TestPath

open Set Filter Topology Gluing

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  (D : L.TestPath a b A B U p drift) {i j : Fin (n+1)} {z : ℂ} {ε δ : ℝ}

open Complex
open Real (smoothTransition)

lemma strip_mem (h : z ∈ D.sector i) : z ∈ L.angularStrip a b i B 2 :=
  ⟨h.1,(le_div_iff₀ (D.rate_pos i h.1)).mpr h.2.1⟩

lemma hol (D : L.TestPath a b A B U p) (h : z ∈ D.sector i) : AnalyticAt ℂ (L.path a b i) z := by
  have ht := ((D.geo i).strip z.re (by linarith [h.1]) z.im (D.strip_mem h).2).2 i le_rfl
  rwa [point_re_im] at ht

lemma smooth (h : z ∈ D.sector i) : ContDiffAt ℝ 1 (L.path a b i) z := by
  have ht := ((D.shape i).strip z.re (by linarith [h.1]) z.im (D.strip_mem h).2).2 i le_rfl
  rwa [point_re_im] at ht

lemma margin_smooth (h : z ∈ D.sector i) : ContDiffAt ℝ 1 (D.margin i) z := by
  have hd := ((D.shape i).rate _ h.1).comp z reCLM.contDiff.contDiffAt
  have hi := imCLM.contDiff.contDiffAt.comp z (D.smooth h)
  exact hd.mul hi.cos

lemma core_near (he : ε ∈ Ioc (0:ℝ) 1) (hz : z ∈ D.core i ε) (hu : -B < z.re) :
    ∀ᶠ w in 𝓝 z, w ∈ D.sector i := by
  obtain ⟨hs,hm⟩ := (D.core_iff he).mp hz
  have hh := (D.levels i he).short z hz
  have hi : |(L.path a b i z).im| < Real.pi/2 := by
    refine lt_of_le_of_ne hs.2.2 fun h => ?_
    rw [margin,cosine,← Real.cos_abs,h,Real.cos_pi_div_two,mul_zero] at hm
    exact he.1.not_ge hm
  have hc := continuous_im.abs.continuousAt.mul
    (((D.shape i).rate _ hu.le).continuousAt.comp continuous_re.continuousAt)
  have ha := continuous_im.abs.continuousAt.comp (D.smooth hs).continuousAt
  filter_upwards [continuous_re.continuousAt.eventually (eventually_gt_nhds hu),
    hc.eventually (eventually_lt_nhds hh),ha.eventually (eventually_lt_nhds hi)]
    with w h₁ h₂ h₃ using ⟨h₁.le,h₂.le,h₃.le⟩

def ramp (ε x : ℝ) : ℝ := smoothTransition ((x-ε)/(ε/4))

lemma ramp_smooth (ε : ℝ) : ContDiff ℝ 1 (ramp ε) :=
  smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

lemma ramp_zero (he : 0 < ε) {x : ℝ} (hx : x ≤ ε) : ramp ε x = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (by positivity))

lemma ramp_one (he : 0 < ε) {x : ℝ} (hx : 5*ε/4 ≤ x) : ramp ε x = 1 :=
  smoothTransition.one_of_one_le ((le_div_iff₀ (by positivity)).mpr (by linarith))

def blend (i : Fin (n+1)) (ε : ℝ) : ℂ → ℂ :=
  (D.core i ε).indicator (fun z => (ramp ε (D.margin i z) : ℂ))

lemma blend_bounds (i) (ε z) : ‖D.blend i ε z‖ ≤ 1 ∧ ‖1-D.blend i ε z‖ ≤ 1 := by
  unfold blend
  by_cases hz : z ∈ D.core i ε
  · rw [indicator_of_mem hz,← ofReal_one,← ofReal_sub,norm_real,norm_real]
    have hl : 0 ≤ ramp ε (D.margin i z) := smoothTransition.nonneg _
    have hr : ramp ε (D.margin i z) ≤ 1 := smoothTransition.le_one _
    rw [Real.norm_of_nonneg hl,Real.norm_of_nonneg (sub_nonneg.mpr hr)]
    exact ⟨hr,by linarith⟩
  simp only [indicator_of_notMem hz,norm_zero,sub_zero,norm_one,zero_le_one,le_refl,and_self]

lemma blend_zero (he : ε ∈ Ioc (0:ℝ) 1) (hz : z ∉ D.core i ε) : D.blend i ε =ᶠ[𝓝 z] 0 := by
  filter_upwards [(CauchyGreen.closedTube_isClosed (D.levels i he).continuous).isOpen_compl.mem_nhds hz]
    with w hw using indicator_of_notMem hw _

lemma blend_formula (he : ε ∈ Ioc (0:ℝ) 1) (hz : z ∈ D.core i ε) (hu : -B < z.re) :
    D.blend i ε =ᶠ[𝓝 z] fun w => (ramp ε (D.margin i w) : ℂ) := by
  filter_upwards [D.core_near he hz hu] with w hw
  by_cases hh : w ∈ D.core i ε
  · exact indicator_of_mem hh _
  have hl : D.margin i w ≤ ε := le_of_not_gt fun h => hh ((D.core_iff he).mpr ⟨hw,h.le⟩)
  simp only [blend,indicator_of_notMem hh,ramp_zero he.1 hl,ofReal_zero]

lemma blend_one (he : ε ∈ Ioc (0:ℝ) 1) (hz : z ∈ D.sector i) (hu : -B < z.re)
    (hm : 5*ε/4 < D.margin i z) : D.blend i ε =ᶠ[𝓝 z] 1 := by
  have hc := (D.core_iff he).mpr ⟨hz,show ε ≤ D.margin i z by linarith [he.1]⟩
  filter_upwards [D.blend_formula he hc hu,
    (D.margin_smooth hz).continuousAt.eventually (eventually_gt_nhds hm)] with w hw hm
  simp only [hw,ramp_one he.1 hm.le,ofReal_one,Pi.one_apply]

lemma blend_smooth (he : ε ∈ Ioc (0:ℝ) 1) (hu : -B < z.re) : ContDiffAt ℝ 1 (D.blend i ε) z := by
  by_cases hz : z ∈ D.core i ε
  · have h := (ramp_smooth ε).contDiffAt.comp z (D.margin_smooth (D.core_sector i he hz))
    exact (ofRealCLM.contDiff.contDiffAt.comp z h).congr_of_eventuallyEq (D.blend_formula he hz hu)
  exact contDiffAt_const.congr_of_eventuallyEq (D.blend_zero he hz)

lemma blend_edge (he : ε ∈ Ioc (0:ℝ) 1) (hz : z ∈ D.core i ε)
    (hh : |z.im| = L.innerLevel a b i B ε z.re) : D.blend i ε z = 0 := by
  rw [blend,indicator_of_mem hz,ramp_zero he.1 (D.core_edge he hz hh).le,ofReal_zero]

lemma blend_active (he : ε ∈ Ioc (0:ℝ) 1) (hu : -B < z.re)
    (hz : z ∉ L.goodCollar a b i ε) : CauchyGreen.dbar (D.blend i ε) z = 0 := by
  by_cases hh : z ∈ D.core i ε
  · obtain ⟨hs,hm⟩ := (D.core_iff he).mp hh
    have ht : 5*ε/4 < D.margin i z := by
      refine lt_of_not_ge fun h => hz ⟨hs.2.1,hs.2.2,?_,?_⟩ <;> unfold margin at hm h <;>
        linarith [he.1]
    rw [dbar_congr (D.blend_one he hs hu ht)]
    exact CauchyGreen.dbar_eq_zero (differentiableAt_const _)
  rw [dbar_congr (D.blend_zero he hh)]
  exact CauchyGreen.dbar_eq_zero (differentiableAt_const _)

end Hilbert16.Flags.Layout.TestPath

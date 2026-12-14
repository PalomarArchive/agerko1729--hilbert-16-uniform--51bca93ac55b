module

public import Hilbert16.Flags.Intrinsic.SeamValue

@[expose] public section

/-! Identification of the first ordinary derivative. The
real targets can be held fixed in a whole neighbourhood.
Uniform convergence of the first jet at the centre then
identifies its limit by the real mean value theorem. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α : Type} {B : Box} {D : System α} {G : StateGraph D B}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {f : B.Scalar}
  {U : Tree D.n Y (D.n+1)} {O : Set (ComplexSpace B.Y)} {ρ : ComplexSpace B.Y → Y}
  {g : B.Y→ℝ}

theorem SeamTests.targets (h : G.SeamTests U ρ O f) (hc : U.Cleared (ρ '' O) 0) :
    ∀ᶠ w in 𝓝 B.b,Tendsto (fun i => (f (B.x i,w):ℂ)) atTop (𝓝 (U.centerValue (ρ (incline B.Y w)))) := by
  obtain ⟨d,_,hd⟩ := hc.first_cost
  obtain ⟨g,hg,he,ha⟩ := hd.pair_lead h.radial.legal
  obtain ⟨a,_,hr,⟨S⟩⟩ := h.real d 0
  rw [Scales.normalize_zero] at hr
  have ht := S.precise h.radial hg ha
  rw [he] at ht
  filter_upwards [B.blur_near ht,Box.ordinary_near (hr.filter_mono B.ranges_le_nearby)] with w ht hr
  have hs := B.hx.prodMk (tendsto_const_nhds (x:=w))
  have hv := hs.mono_right (prod_mono B.free_le_blur le_rfl)
  have hu : ∀ᶠ i in atTop,‖a (B.x i,w)-U.centerValue (ρ (incline B.Y w))‖ ≤ (G.W.Z (Fin.last D.n) (B.x i,w))⁻¹ :=
    hv.eventually ht
  have he := squeeze_zero_norm' hu (tendsto_inv_atTop_zero.comp ((G.terminal_blur w).comp hv))
  exact (tendsto_sub_nhds_zero_iff.mp he).congr' (hs.eventually hr)

theorem target_slope {a : B.Y→ℝ} (h : B.Limits f g) (ha : AnalyticAt ℝ a B.b)
    (ht : ∀ᶠ w in 𝓝 B.b,Tendsto (fun i => f (B.x i,w)) atTop (𝓝 (a w))) (v : B.Y) :
    axial a 1 v B.b = axial g 1 v B.b := by
  have hs : B.VanishesAtTargets (Box.residual f a 0 v) := by
    rw [Box.residual_zero]
    filter_upwards [ht] with w ht
    simpa only [sub_self] using ht.sub_const (a w)
  have hd := (h.jets 1 v).sub ((axial_analytic ha 1 v).continuousAt.tendsto.comp tendsto_snd)
  by_contra hn
  let c := |axial g 1 v B.b-axial a 1 v B.b|
  have hc : 0<c := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hn))
  have hb : ∀ᶠ q in B.ranges,c/2 ≤ |Box.residual f a 1 v q| :=
    hd.abs.eventually_const_le (half_lt_self hc)
  exact (Box.residual_along h.analytic ha 0 v).not_away hs
    ((Box.ordinary_near hb).frequently.mono fun _ hh => ⟨_,half_pos hc,hh⟩)

theorem SeamTests.slope (h : G.SeamTests U ρ O f) (hc : U.Cleared (ρ '' O) 0)
    (hl : B.Limits f g) (v : B.Y) :
    HasDerivAt (fun t : ℝ => U.centerValue (ρ (incline B.Y (B.b+t • v))))
      (axial g 1 v B.b:ℂ) 0 := by
  let a := U.centerValue ∘ ρ ∘ incline B.Y
  have ha : AnalyticAt ℝ a B.b := by
    have hb := mem_of_mem_nhds h.radial.near
    have hh : AnalyticAt ℂ (U.centerValue ∘ ρ) (incline B.Y B.b) := by
      rw [Tree.center_array]
      exact (h.radial.legal.analytic_array _ _ (mem_image_of_mem _ hb)).comp (h.radial.analytic _ hb)
    exact (hh.restrictScalars (𝕜:=ℝ)).comp ((incline B.Y).analyticAt _)
  have hr := (Complex.reCLM.analyticAt _).comp ha
  have ht := h.targets hc
  have he := target_slope hl hr (ht.mono fun _ ht => Complex.continuous_re.continuousAt.tendsto.comp ht) v
  have hz : Complex.ofReal ∘ Complex.re ∘ a =ᶠ[𝓝 B.b] a := by
    filter_upwards [ht] with w ht
    exact tendsto_nhds_unique (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (Complex.continuous_re.continuousAt.tendsto.comp ht)) ht
  have hv : Tendsto (fun t : ℝ => B.b+t • v) (𝓝 0) (𝓝 B.b) := by
    have he : Continuous (fun t : ℝ => B.b+t • v) := by fun_prop
    simpa using he.tendsto 0
  have hd := axial_deriv hr 0 v
  simp only [axial_zero,zero_add,he] at hd
  exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt _ hd).congr_of_eventuallyEq (hv.eventually hz.symm)

end Hilbert16.Insertion.StateGraph


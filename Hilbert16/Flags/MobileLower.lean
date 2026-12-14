module

public import Hilbert16.Flags.SlideParameter

@[expose] public section

/-! When the linked scales do not change in the distinguished
direction, the regular contact rule preserves the intrinsic
differential ring over every refinement of the lower chart. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α : Type} {B : Box} {D : System α} {G : StateGraph D B}
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ} {A : B.Axis} {H : StateGraph D A.rest}
  {u : A.rest.Scalar} {K F : B.Scalar}
  {G₀ : StateGraph D B} (h : G.Approximates G₀ bg)
include h

lemma Approximates.pivot_profile (hK : K ∈ G.chart.mobile.full) (hr : A.RootGraph K u) :
    ∃ g, B.Converges K g ∧ deriv (A.profile g) A.t ≠ 0 := by
  have hh := h.ring_le hK
  obtain ⟨U,hU,hF⟩ := h.linked.probe.bounded_trim (Box.GermRing.mem hh) (Box.bounded_of_limit hr.base)
  have hg := (Complex.reCLM.analyticAt _).comp
    ((hU.analytic_center.restrictScalars (𝕜 := ℝ)).comp ((incline B.Y).analyticAt _))
  have hc := h.linked.probe.core_limit hU.core hF
  exact ⟨_,hc,(hr.profile ((h.linked.probe.presented_differentiated hh).limits hg hc)).2⟩

theorem Approximates.mobile_section (hK : K ∈ G.chart.mobile.full) (hr : A.RootGraph K u)
    (hp : G.Projects H) (hf : F ∈ G.chart.mobile.ring) :
    F ∘ A.plan u ∈ H.chart.mobile.ring := by
  obtain ⟨v,hv,hd⟩ := h.pivot_profile hK hr
  intro β T E I bh hi g R
  let P := axisParameter A
  let Q := hp.slide hi R
  let r := liftAxis A g
  have he := P.linked I hi
  have hb := hr.base.comp Q.goes
  have hz : ∀ᶠ w in E.nearby,(K ∘ r) (P.sectionAt (u ∘ g) w) = 0 := R.ambient.eventually hr.zero
  have hu := hr.near_limit.comp R.ambient
  have hc : Continuous A.read := continuous_const.add A.e.continuous
  have ha : ∀ᶠ t in 𝓝 A.t, Tendsto (fun w => K (r (P.join E (w,t)))) E.ranges (𝓝 (A.profile v t)) := by
    have ht : Tendsto (fun t => A.read (A.b,t)) (𝓝 A.t) (𝓝 B.b) := by
      have hh := (hc.tendsto (A.b,A.t)).comp (tendsto_const_nhds.prodMk_nhds tendsto_id)
      rw [show A.read (A.b,A.t) = B.b from A.read_coords _] at hh
      exact hh
    filter_upwards [ht.eventually hv] with t hv
    have ht : Tendsto (fun w => A.put (w,t)) A.rest.ranges (B.free ×ˢ 𝓝 (A.read (A.b,t))) :=
      tendsto_fst.prodMk ((hc.tendsto _).comp (tendsto_snd.prodMk_nhds tendsto_const_nhds))
    exact hv.comp (ht.comp R.goes)
  exact P.signed_section hi ((Box.GermRing.mem hK) he Q) hb hz hu ha hd (hf he Q)

theorem Approximates.mobile_pull (hK : K ∈ G.chart.mobile.full) (hr : A.RootGraph K u)
    (hp : G.Projects H) (hf : F ∈ G.chart.mobile.full) :
    F ∘ A.plan u ∈ H.chart.mobile.full :=
  Box.GermRing.pull (S := H.chart.mobile) G.chart.mobile_operations hK hr
    (fun _ hh => h.mobile_section hK hr hp (Box.GermRing.mem hh)) hf

omit h

theorem Linked.mobile_lower (h : G.Linked bg) (hm : G.Motion) {m : ℕ} (C : A.Contacts F m)
    (hf : F ∈ G.chart.mobile.full)
    (hp : ∀ᶠ z in 𝓝 (incline A.E A.b,(A.t:ℂ)), ∀ i,
      D.M.dep i → bg i (A.complexRead z) = bg i (A.complexBase z.1)) :
    ∃ H : StateGraph D A.rest, H.c = G.c ∧ H.push =ᶠ[A.rest.nearby] G.push ∘ embed C ∧
      H.Linked (fun i => bg i ∘ A.complexBase) ∧ H.Motion ∧
      ∀ f ∈ G.chart.mobile.full, f ∘ embed C ∈ H.chart.mobile.full := by
  obtain ⟨H,hc,hu,hg,_⟩ := h.lower C (h.approximates.ring_le hf) hp
  have hw : A.Aligned G.W H.W C.base := fun i => hu.symm.fun_comp (D.W.Z i)
  have hv := A.root_contact C
  have ht : ∀ f ∈ G.chart.mobile.full, f ∘ embed C ∈ H.chart.mobile.full :=
    fun _ ht => h.approximates.mobile_pull (Box.GermRing.jet hf (m-1) A.dir) hv (h.projects hv hw hp) ht
  exact ⟨H,hc,hu,hg,hm.restrict hu ht,ht⟩

theorem ReadAxis.mobile_lower (h : G.ReadAxis A) (hm : G.Motion) {m : ℕ} (C : A.Contacts F m)
    (hf : F ∈ G.chart.mobile.full) :
    ∃ H : StateGraph D A.rest, H.c = G.c ∧ H.push =ᶠ[A.rest.nearby] G.push ∘ embed C ∧ H.Motion ∧
      ∀ f ∈ G.chart.mobile.full, f ∘ embed C ∈ H.chart.mobile.full := by
  obtain ⟨H,hc,hh⟩ := G.lower C
  have hu : H.push =ᶠ[A.rest.nearby] G.push ∘ embed C := eventually_bind.mpr hh
  have ht : ∀ f ∈ G.chart.mobile.full, f ∘ embed C ∈ H.chart.mobile.full :=
    fun _ ht => h.pull (A.root_contact C) hu (Box.GermRing.jet hf (m-1) A.dir) ht
  exact ⟨H,hc,hu,hm.restrict hu ht,ht⟩

end Hilbert16.Insertion.StateGraph


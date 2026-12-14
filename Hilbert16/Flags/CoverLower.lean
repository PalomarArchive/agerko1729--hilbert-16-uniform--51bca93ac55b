module

public import Hilbert16.Flags.VerticalSigned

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
  (h : G.Linked bg)
include h

lemma Linked.pivot_profile (hK : K ∈ G.chart.universal.full) (hr : A.RootGraph K u) :
    ∃ g, B.Converges K g ∧ deriv (A.profile g) A.t ≠ 0 := by
  have hh := h.universal_le hK
  obtain ⟨U,hU,hF⟩ := h.probe.bounded_trim (Box.GermRing.mem hh) (Box.bounded_of_limit hr.base)
  have hg := (Complex.reCLM.analyticAt _).comp
    ((hU.analytic_center.restrictScalars (𝕜 := ℝ)).comp ((incline B.Y).analyticAt _))
  have hc := h.probe.core_limit hU.core hF
  exact ⟨_,hc,(hr.profile ((h.probe.presented_differentiated hh).limits hg hc)).2⟩

theorem Linked.universal_section (hK : K ∈ G.chart.universal.full) (hr : A.RootGraph K u)
    (hp : G.Projects H) (hf : F ∈ G.chart.universal.ring) :
    F ∘ A.plan u ∈ H.chart.universal.ring := by
  obtain ⟨v,hv,hd⟩ := h.pivot_profile hK hr
  intro β T E I bh hi g R
  let P := axisParameter A
  let Q := hp.cover R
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

theorem Linked.universal_pull (hK : K ∈ G.chart.universal.full) (hr : A.RootGraph K u)
    (hp : G.Projects H) (hf : F ∈ G.chart.universal.full) :
    F ∘ A.plan u ∈ H.chart.universal.full :=
  Box.GermRing.pull (S := H.chart.universal) G.chart.universal_operations hK hr
    (fun _ hh => h.universal_section hK hr hp (Box.GermRing.mem hh)) hf

theorem Linked.universal_lower {m : ℕ} (C : A.Contacts F m) (hf : F ∈ G.chart.universal.full)
    (hp : ∀ᶠ z in 𝓝 (incline A.E A.b,(A.t:ℂ)), ∀ i,
      D.M.dep i → bg i (A.complexRead z) = bg i (A.complexBase z.1)) :
    ∃ H : StateGraph D A.rest, H.c = G.c ∧ H.push =ᶠ[A.rest.nearby] G.push ∘ embed C ∧
      H.Linked (fun i => bg i ∘ A.complexBase) ∧
      ∀ f ∈ G.chart.universal.full, f ∘ embed C ∈ H.chart.universal.full := by
  obtain ⟨H,hc,hu,hg,_⟩ := h.lower C (h.universal_le hf) hp
  have hw : A.Aligned G.W H.W C.base := fun i => hu.symm.fun_comp (D.W.Z i)
  have hv := A.root_contact C
  exact ⟨H,hc,hu,hg,fun _ ht => h.universal_pull (Box.GermRing.jet hf (m-1) A.dir) hv (h.projects hv hw hp) ht⟩

end Hilbert16.Insertion.StateGraph


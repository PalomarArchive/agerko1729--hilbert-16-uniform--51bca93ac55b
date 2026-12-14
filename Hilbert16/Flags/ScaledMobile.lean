module

public import Hilbert16.Flags.MobileTube

@[expose] public section

/-! The normalized pivot has a nonzero limiting derivative.
Applying ordinary analytic solution after every permitted
change of scale gives a solution in the mobile ring. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.StateGraph.MobileTube
open Flags Layout Elimination Complexify Box.GermRing
variable {α : Type} {D : System α} {B : Box} {A : B.Axis}
  {G : StateGraph D B} {H : StateGraph D A.rest} {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ}
  {a r u : A.rest.Scalar} {K : B.Scalar} {s : ℝ}
  (h : G.MobileTube H a r) (hl : G.Linked bg) (hk : K ∈ G.chart.mobile.full)
  (hu : A.RootGraph K u) (hs : Tendsto ((u-a)/r) A.rest.nearby (𝓝 s))
include h hl hk hu hs

theorem normalized : (u-a)/r ∈ H.chart.mobile.ring := by
  intro β T J I bd hi p R
  let P : Parameter := ⟨id,strictMono_id,fun _ => s,s,tendsto_const_nhds⟩
  let E := P.box J
  let q := p ∘ P.old J
  let Q := P.slide R
  let S := (P.graph I).presented (P.background I bd)
  let V : E.Scalar := fun w => A.scaled K a r (q w,P.value J w)
  let t := ((u-a)/r) ∘ p
  have he := P.linked I hi
  have ht : (P.value J : E.Scalar) ∈ S.ring := mem (he.probe.presented_ordinary analyticAt_snd)
  have hd := Box.tendsto_nearby (P.values J) (.of_forall fun _ => (P.value J).continuous.continuousAt)
  let W := h.slide hl he Q ht hd
  have hv : V ∈ S.ring := by
    have hf := S.ring.mul_mem ((mem hk) he W) (h.inverse he Q)
    exact S.germ hf (.of_forall fun _ => (div_eq_mul_inv _ _).symm)
  obtain ⟨c,hc,hc'⟩ := hu.simple
  let f := fun z : ℝ => c*(z-s)
  have hf (z : ℝ) : Tendsto (A.scaled K a r) (A.rest.ranges ×ˢ 𝓝 z) (𝓝 (f z)) :=
    hu.scaled_limit ((Box.GermRing.analytic hk).filter_mono B.ranges_le_nearby) hc'
      (h.frozen.limit.mono_left A.rest.ranges_le_nearby) (h.limit.mono_left A.rest.ranges_le_nearby)
      (h.nonzero.filter_mono A.rest.ranges_le_nearby) (hs.mono_left A.rest.ranges_le_nearby) z
  have hx : Tendsto V E.ranges (𝓝 0) := by
    have ht := (hf s).comp (Q.goes.prodMk (P.values J))
    simp only [f,sub_self,mul_zero] at ht
    exact ht
  have hz : ∀ᶠ w in J.nearby, V (P.sectionAt t w) = 0 := by
    filter_upwards [R.ambient.eventually h.nonzero,R.ambient.eventually hu.zero] with w hw he
    change A.field K (p w,a (p w) + r (p w) * ((u (p w) - a (p w)) / r (p w))) / r (p w) = 0
    rw [mul_div_cancel₀ _ hw,add_sub_cancel]
    exact div_eq_zero_iff.mpr (Or.inl he)
  have hd : deriv f s ≠ 0 := by
    have he := (((hasDerivAt_id s).sub_const s).const_mul c).deriv
    change deriv f s = c * 1 at he
    rw [he,mul_one]
    exact hc
  have hh : ∀ᶠ z in 𝓝 s,Tendsto (fun w => V (P.join J (w,z))) J.ranges (𝓝 (f z)) :=
    .of_forall fun z => (hf z).comp (R.goes.prodMk tendsto_const_nhds)
  exact P.signed_section hi hv hx hz (hs.comp R.ambient) hh hd ht

omit hl hk hu hs in
lemma arc : tubeAt A a r id ((u-a)/r) =ᶠ[A.rest.nearby] A.plan u := by
  filter_upwards [h.nonzero] with w hw
  change A.put (w,a w + r w * ((u w - a w) / r w)) = A.put (w,u w)
  rw [mul_div_cancel₀ _ hw,add_sub_cancel]

omit hl hk hu in
lemma root_offsets (i : Fin (D.n+1)) :
    Tendsto (G.W.Z i ∘ A.plan u - H.W.Z i) A.rest.nearby (𝓝 0) :=
  (h.offsets tendsto_id hs i).congr' (((h.arc (u := u)).fun_comp (G.W.Z i)).sub .rfl)

theorem substitute {F : B.Scalar} (hf : F ∈ G.chart.mobile.ring) :
    F ∘ A.plan u ∈ H.chart.mobile.ring := by
  intro β T J I bd hi p R
  have ht : (u-a)/r ∈ H.chart.mobile.ring := h.normalized hl hk hu hs
  have hv := hf hi (h.slide hl hi R (ht hi R) (hs.comp R.ambient))
  exact (I.presented bd).germ hv (((h.arc (u := u)).comp_tendsto R.ambient).fun_comp F)

theorem pull {F : B.Scalar} (hf : F ∈ G.chart.mobile.full) :
    F ∘ A.plan u ∈ H.chart.mobile.full :=
  Box.GermRing.pull (S := H.chart.mobile) G.chart.mobile_operations hk hu (fun _ hF => h.substitute hl hk hu hs (mem hF)) hf

end Hilbert16.Insertion.StateGraph.MobileTube


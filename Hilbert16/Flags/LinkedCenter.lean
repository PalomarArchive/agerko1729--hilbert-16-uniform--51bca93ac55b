module

public import Hilbert16.Flags.ScaledSlide

@[expose] public section

/-! Recertifying a computed background at a regular root
whose displacement is subordinate to the dependent scales. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Elimination Complexify Box.GermRing
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B} {A : B.Axis} {H I : StateGraph D A.rest}
  {a r u : A.rest.Scalar} {K : B.Scalar} {s : ℝ} {bg : Fin (D.n+1) → ComplexSpace A.rest.Y → ℂ}

structure WidthAt (H : StateGraph D B) (bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ)
    (r : B.Scalar) : Prop where
  small : H.Increment bg r
  inverse : r⁻¹ ∈ (H.presented bg).ring
  nonzero : ∀ᶠ w in B.nearby, r w ≠ 0

variable (h : G.AffineAxis A) (ha : G.Frozen H a) (hh : H.Linked bg) (hc : a ∈ (H.presented bg).ring)
  (hr : H.WidthAt bg r) (hK : K ∈ G.chart.mobile.full) (hu : A.RootGraph K u)
  (hs : Tendsto ((u-a)/r) A.rest.nearby (𝓝 s))
include h ha hh hc hr hK hu hs

theorem AffineAxis.scaled_root : (u-a)/r ∈ (H.presented bg).ring := by
  let P : Parameter := ⟨id,strictMono_id,fun _ => s,s,tendsto_const_nhds⟩
  let J := A.rest
  let V := A.scaled K a r ∘ P.split J
  obtain ⟨c,hc₀,hc'⟩ := hu.simple
  let f := fun t : ℝ => c*(t-s)
  have hl (t : ℝ) : Tendsto (A.scaled K a r) (A.rest.ranges ×ˢ 𝓝 t) (𝓝 (f t)) :=
    hu.scaled_limit ((Box.GermRing.analytic hK).filter_mono B.ranges_le_nearby) hc'
      (ha.limit.mono_left J.ranges_le_nearby) (hr.small.limit.mono_left J.ranges_le_nearby)
      (hr.nonzero.filter_mono J.ranges_le_nearby) (hs.mono_left J.ranges_le_nearby) t
  have hx : Tendsto V (P.box J).ranges (𝓝 0) := by
    have ht := (hl s).comp ((P.goes J).prodMk (P.values J))
    simp only [f,sub_self,mul_zero] at ht
    exact ht
  have hv := h.scaled_equation ha hh hc hr.small P hr.inverse hK
  have hz : ∀ᶠ w in J.nearby, V (P.sectionAt ((u-a)/r) w) = 0 := by
    filter_upwards [hr.nonzero,hu.zero] with w hw he
    change A.field K (w,a w + r w * ((u w - a w) / r w)) / r w = 0
    rw [mul_div_cancel₀ _ hw,add_sub_cancel]
    exact div_eq_zero_iff.mpr (Or.inl he)
  have hd : deriv f s ≠ 0 := by
    have he := (((hasDerivAt_id s).sub_const s).const_mul c).deriv
    change deriv f s = c * 1 at he
    rw [he,mul_one]
    exact hc₀
  have ht : ∀ᶠ t in 𝓝 s,Tendsto (fun w => V (P.join J (w,t))) J.ranges (𝓝 (f t)) :=
    .of_forall fun t => (hl t).comp (tendsto_id.prodMk tendsto_const_nhds)
  exact P.signed_section hh hv hx hz hs ht hd (F := P.value J)
    (mem ((P.linked H hh).probe.presented_ordinary analyticAt_snd))

theorem AffineAxis.root_increment : H.Increment bg (u-a) :=
  (hr.small.mul (h.scaled_root ha hh hc hr hK hu hs) hs).congr (hr.nonzero.mono fun _ hx => mul_div_cancel₀ _ hx)

theorem AffineAxis.center_proxy (he : I.push =ᶠ[A.rest.nearby] G.push ∘ A.plan u) :
    I.Approximates H bg := by
  have hf := h.root_increment ha hh hc hr hK hu hs
  have hd := h.displacements ha hh tendsto_id .rfl hf
  have hg (i : Fin (D.n+1)) : H.Increment bg (I.W.Z i - H.W.Z i) := by
    have hv := hd i.rev
    rw [Fin.rev_rev] at hv
    exact hv.congr ((he.symm.fun_comp (D.W.Z i)).sub .rfl)
  exact ⟨hh,fun i => (hg i).1,fun i => (hg i).limit⟩

end Hilbert16.Insertion.StateGraph



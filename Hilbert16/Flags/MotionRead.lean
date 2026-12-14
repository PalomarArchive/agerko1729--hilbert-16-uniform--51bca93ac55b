module

public import Hilbert16.Flags.Slide

@[expose] public section

/-! Recertifying a transfer profile after motion of its
actual ordinary arguments and small independent scale shifts. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α β : Type} {B J : Box} {D : System α} {E : System β}
  {G : StateGraph D B} {H : StateGraph E J} {bh : Fin (E.n+1) → ComplexSpace J.Y → ℂ}
  {g : J.X × J.Y → B.X × B.Y} (P : G.chart.Slide H bh g) (h : H.Linked bh)
include P h

theorem Linked.action_read {F : Point D.n (ComplexSpace B.Y) → ℂ} {u : ComplexSpace B.Y → ℂ}
    (hf : D.M.UniformAction (incline B.Y B.b) F u) :
    ∃ U, E.M.LocalResolved bh (incline J.Y J.b) U ∧
      U.root ∘ H.pointAt (incline J.Y) Prod.snd =ᶠ[J.nearby] F ∘ G.pointAt (incline B.Y) Prod.snd ∘ g := by
  let R := rateSlide P
  let j := invFun R.index
  have he : ∀ i, j (R.index i) = i := leftInverse_invFun R.inc.injective
  let f := fun w k => (G.W.Z (j k).rev ∘ g - H.W.Z (R.index (j k)).rev) w
  have ht : Tendsto f J.nearby (𝓝 0) := tendsto_pi_nhds.mpr fun i => P.small (j i)
  obtain ⟨S,s,hS,hs,ha⟩ := h.trace_tuple (fun i => P.offset (j i)) ht
  let k := realCoords B.Y
  have hy := (k.continuous.tendsto _).comp P.ord_limit
  obtain ⟨T,t,hT,hb,hc⟩ := h.trace_tuple (fun i => P.ordinary ((ContinuousLinearMap.proj i).comp k.toContinuousLinearMap)) hy
  have hw : (s (incline J.Y J.b),t (incline J.Y J.b)) = (0,incline B.Y B.b) := by
    rw [hs,hb]
    exact Prod.ext (funext fun _ => Complex.ofReal_zero) rfl
  obtain ⟨U,hU,hu,_⟩ := hf.move R (faithful_slide P) h.analytic (hS.prod hT) hw
  refine ⟨U,hU,(hu.comp_tendsto h.probe.interior).trans ?_⟩
  filter_upwards [ha,hc] with w ha hc
  let z := H.pointAt (incline J.Y) Prod.snd w
  change F ((z.1 + S z) ∘ R.index,T z) = F (G.pointAt (incline B.Y) Prod.snd (g w))
  refine congrArg F (Prod.ext (funext fun i => ?_) hc)
  change (H.W.Z (R.index i).rev w : ℂ) + S z (R.index i) = (G.W.Z i.rev (g w):ℂ)
  change S z = _ at ha
  rw [congrFun ha]
  change _ + (f w (R.index i):ℂ) = _
  simp only [f,he,Pi.sub_apply,comp_apply,Complex.ofReal_sub,add_sub_cancel]

end Hilbert16.Insertion.StateGraph



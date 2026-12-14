module

public import Hilbert16.Flags.SignedContour
public import Hilbert16.Flags.CoreContact

@[expose] public section

/-! When all linked background components project through the new ordinary
chart, a signed pivot admits implicit elimination. All signed readouts
are pulled to the new chart, including unbounded readouts. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α : Type} {B : Box} {D : System α} {A : B.Axis}
  {G : StateGraph D B} {H : StateGraph D A.rest}
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ} {bh : Fin (D.n+1) → ComplexSpace A.E → ℂ}
  {u : A.rest.Scalar} {K : B.Scalar}

theorem Probe.presented_center (h : G.Probe (incline B.Y) bg Prod.snd)
    (hK : G.Presented (incline B.Y) bg Prod.snd K) (hdK : G.W.Differentiated K) (hc : A.RootGraph K u) (hw : A.Aligned G.W H.W u)
    (hv : H.Probe (incline A.E) bh Prod.snd)
    (hp : ∀ᶠ z in 𝓝 (incline A.E A.b,(A.t:ℂ)), ∀ i, D.M.dep i → bg i (A.complexRead z) = bh i z.1) :
    ∃ (V : Tree D.n (ComplexSpace A.E × ℂ) (D.n+1)), D.M.LocalResolved (liftBG bh ℂ) (incline A.E A.b,(A.t:ℂ)) V ∧
      ∃ s : D.M.CoreSolution bh (incline A.E A.b) (A.t:ℂ) V.root V.centerValue,
        s.value ∘ H.pointAt (incline A.E) Prod.snd =ᶠ[A.rest.nearby] Complex.ofReal ∘ u := by
  let x := incline A.E A.b
  let y := incline B.Y B.b
  obtain ⟨U,hU,hF⟩ := h.bounded_trim hK (Box.bounded_of_limit hc.base)
  have hf := hU.core
  have hr : A.complexRead (x,A.t) = y := A.complexBase_at
  have hz : U.centerValue y = 0 := by
    have : B.ranges.NeBot := B.hits.neBot
    have ht := ((hf.at_base.2.2.comp h.interior).congr' hF).mono_left B.ranges_le_nearby
    exact tendsto_nhds_unique ht (Complex.continuous_ofReal.continuousAt.tendsto.comp hc.base)
  have hg := (Complex.reCLM.analyticAt _).comp
    ((hf.at_base.1.restrictScalars (𝕜 := ℝ)).comp ((incline B.Y).analyticAt _))
  obtain ⟨_,hd⟩ := hc.profile (hdK.limits hg (h.core_limit hf hF))
  have hu : D.M.CoreValue (liftBG bh ℂ) (x,(A.t:ℂ))
      (U.root ∘ Prod.map id A.complexRead) (U.centerValue ∘ A.complexRead) := by
    change D.M.CoreValue bg y _ _ at hf
    rw [← hr] at hf
    exact (hf.map (A.analytic_complexRead _)).change hp
  let P := fun t : ℂ => U.centerValue (A.complexRead (x,t))
  have hP : AnalyticAt ℂ P A.t := hu.at_base.1.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have heP : A.profile (Complex.re ∘ U.centerValue ∘ incline B.Y) = fun t : ℝ => (P t).re := by
    funext t; exact congrArg (Complex.re ∘ U.centerValue) (A.complexRead_eq _ _).symm
  change deriv (A.profile (Complex.re ∘ U.centerValue ∘ incline B.Y)) A.t ≠ 0 at hd
  rw [heP,hP.differentiableAt.hasDerivAt.real_of_complex.deriv] at hd
  have hn : deriv P A.t ≠ 0 := fun h => hd (congrArg Complex.re h)
  obtain ⟨s⟩ := hu.solve (by rw [comp_apply,hr,hz]) hn
  let V := U.mapOrd A.complexRead
  have hV : D.M.LocalResolved (liftBG bh ℂ) (x,(A.t:ℂ)) V := by
    change D.M.LocalResolved bg y U at hU
    rw [← hr] at hU
    exact (hU.mapOrd (A.analytic_complexRead _)).change hp
  refine ⟨V,hV,?_⟩
  dsimp only [V]
  rw [Tree.mapOrd_root,Tree.mapOrd_center]
  refine ⟨s,hv.core_select s (Complex.continuous_ofReal.continuousAt.tendsto.comp hc.near_limit) ?_⟩
  filter_upwards [eventually_all.mpr hw,hc.nearby.eventually hF,hc.zero] with w hw hF hz
  have he : G.pointAt (incline B.Y) Prod.snd (A.plan u w) =
      Prod.map id A.complexRead (append (H.pointAt (incline A.E) Prod.snd w,(u w:ℂ))) :=
    Prod.ext (funext fun j => congrArg Complex.ofReal (hw j.rev)) (A.complexRead_eq w.2 (u w)).symm
  exact (congrArg U.root he).symm.trans (hF.trans (congrArg Complex.ofReal hz))

theorem Probe.presented_pull (h : G.Probe (incline B.Y) bg Prod.snd)
    (hK : G.Presented (incline B.Y) bg Prod.snd K) (hdK : G.W.Differentiated K)
    (hc : A.RootGraph K u) (hw : A.Aligned G.W H.W u) (hv : H.Probe (incline A.E) bh Prod.snd)
    (hp : ∀ᶠ z in 𝓝 (incline A.E A.b,(A.t:ℂ)), ∀ i, D.M.dep i → bg i (A.complexRead z) = bh i z.1)
    {F : B.Scalar} (hf : G.Presented (incline B.Y) bg Prod.snd F) :
    H.Presented (incline A.E) bh Prod.snd (F ∘ A.plan u) := by
  obtain ⟨V,hV,s,hs⟩ := h.presented_center hK hdK hc hw hv hp
  obtain ⟨U,J,hj,hU,hF⟩ := hf
  have he : D.M.LocalSigned bg (A.complexRead (incline A.E A.b,(A.t:ℂ))) U := by
    have hr : A.complexRead (incline A.E A.b,(A.t:ℂ)) = incline B.Y B.b := A.complexBase_at
    rw [hr]
    exact ⟨J,hj,hU⟩
  have hU' : D.M.LocalSigned (liftBG bh ℂ) (incline A.E A.b,(A.t:ℂ)) (U.mapOrd A.complexRead) :=
    (he.mapOrd (A.analytic_complexRead _)).change hp
  obtain ⟨R,⟨W,hW,hR⟩,he⟩ := s.evaluate_signed hV hU'
  refine ⟨R,W,hW,hR,?_⟩
  filter_upwards [eventually_all.mpr hw,hc.nearby.eventually hF,hv.interior.eventually he,hs] with w hw hF he hs
  have ht : G.pointAt (incline B.Y) Prod.snd (A.plan u w) =
      Prod.map id A.complexRead (append (H.pointAt (incline A.E) Prod.snd w,(u w:ℂ))) :=
    Prod.ext (funext fun j => congrArg Complex.ofReal (hw j.rev)) (A.complexRead_eq w.2 (u w)).symm
  change s.value (H.pointAt (incline A.E) Prod.snd w) = (u w:ℂ) at hs
  rw [he,fiber,Tree.mapOrd_root,comp_apply,hs,← ht]
  exact hF

end Hilbert16.Insertion.StateGraph



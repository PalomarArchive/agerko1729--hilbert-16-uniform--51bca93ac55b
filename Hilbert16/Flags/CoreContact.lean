module

public import Hilbert16.Flags.BoundedRecovery

@[expose] public section

/-! A bounded signed pivot gives a holomorphic branch on the complex
cores of a projected chart without assuming a clean expansion of the pivot. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type*} {Y : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bh bg : Fin (n+1) → Y → ℂ} {y : Y}

lemma interiorFilter_change (he : ∀ᶠ u in 𝓝 y,∀ i,L.dep i → bh i u = bg i u) :
    L.interiorFilter bg y ≤ L.interiorFilter bh y := by
  rintro s ⟨J,hj,d,h⟩
  refine ⟨_,inter_mem hj he,d,?_⟩
  filter_upwards [h] with A h β m _ B U p T ord K hi
  refine h T ⟨hi.subset.trans inter_subset_left,hi.band,?_,hi.control⟩
  filter_upwards [hi.background,hi.band.mem] with w hw hm i ht
  exact ((hi.subset hm).2 i ht).trans (hw i ht)

lemma CoreValue.change {F : Point n Y → ℂ} {g : Y → ℂ} (h : L.CoreValue bh y F g)
    (he : ∀ᶠ u in 𝓝 y,∀ i,L.dep i → bh i u = bg i u) : L.CoreValue bg y F g := by
  filter_upwards [h,eventually_eventually_nhds.mpr he] with u h he
  have ht := interiorFilter_change he
  exact ⟨h.1,h.2.1.filter_mono ht,h.2.2.mono_left ht⟩

end Hilbert16.Flags.Layout

namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α : Type} {B : Box} {D : System α} {A : B.Axis}
  {G : StateGraph D B} {H : StateGraph D A.rest}
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ} {bh : Fin (D.n+1) → ComplexSpace A.E → ℂ}
  {u : A.rest.Scalar} {K : B.Scalar}

theorem Calculus.core_center (h : G.Calculus (incline B.Y) bg Prod.snd)
    (hK : K ∈ G.physical (incline B.Y) bg Prod.snd) (hc : A.RootGraph K u) (hw : A.Aligned G.W H.W u)
    (hv : H.Probe (incline A.E) bh Prod.snd)
    (hp : ∀ᶠ z in 𝓝 (incline A.E A.b,(A.t:ℂ)), ∀ i, D.M.dep i → bg i (A.complexRead z) = bh i z.1) :
    ∃ (U : Tree D.n (ComplexSpace B.Y) (D.n+1)) (J : Set (ComplexSpace B.Y)), J ∈ 𝓝 (incline B.Y B.b) ∧
      D.M.Certified bg J U le_rfl ∧ (∀ᶠ r in atTop, D.M.OuterAll r bg J U.root) ∧ U.Cleared J 0 ∧
      U.root ∘ G.pointAt (incline B.Y) Prod.snd =ᶠ[B.nearby] Complex.ofReal ∘ K ∧
      ∃ s : D.M.CoreSolution bh (incline A.E A.b) (A.t:ℂ)
        (U.root ∘ Prod.map id A.complexRead) (U.centerValue ∘ A.complexRead),
        s.value ∘ H.pointAt (incline A.E) Prod.snd =ᶠ[A.rest.nearby] Complex.ofReal ∘ u := by
  let x := incline A.E A.b
  let y := incline B.Y B.b
  obtain ⟨U,J,hj,hU,ha,he,hf,hF⟩ := h.probe.bounded_core hK (Box.bounded_of_limit hc.base)
  have hr : A.complexRead (x,A.t) = y := A.complexBase_at
  have hz : U.centerValue y = 0 := by
    have : B.ranges.NeBot := B.hits.neBot
    have ht := ((hf.at_base.2.2.comp h.probe.interior).congr' hF).mono_left B.ranges_le_nearby
    exact tendsto_nhds_unique ht (Complex.continuous_ofReal.continuousAt.tendsto.comp hc.base)
  have hg := (Complex.reCLM.analyticAt _).comp
    ((hf.at_base.1.restrictScalars (𝕜 := ℝ)).comp ((incline B.Y).analyticAt _))
  obtain ⟨_,hd⟩ := hc.profile ((h.differentiated hK).limits hg (h.probe.core_limit hf hF))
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
  refine ⟨U,J,hj,hU,ha,he,hF,s,hv.core_select s (Complex.continuous_ofReal.continuousAt.tendsto.comp hc.near_limit) ?_⟩
  filter_upwards [eventually_all.mpr hw,hc.nearby.eventually hF,hc.zero] with w hw hF hz
  have he : G.pointAt (incline B.Y) Prod.snd (A.plan u w) =
      Prod.map id A.complexRead (append (H.pointAt (incline A.E) Prod.snd w,(u w:ℂ))) :=
    Prod.ext (funext fun j => congrArg Complex.ofReal (hw j.rev)) (A.complexRead_eq w.2 (u w)).symm
  exact (congrArg U.root he).symm.trans (hF.trans (congrArg Complex.ofReal hz))

end Hilbert16.Insertion.StateGraph



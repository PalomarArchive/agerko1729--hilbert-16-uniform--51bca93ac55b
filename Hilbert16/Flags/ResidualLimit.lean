module

public import Hilbert16.Flags.ResidualProxy

@[expose] public section

/-! Freeze the limiting profile root before rescaling the regular equation. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination
open Flags
variable {B : Box} {A : B.Axis} {K : B.Scalar} {u : A.rest.Scalar} {g : B.Y → ℝ}

lemma Scales.First.pos_of_small {n : ℕ} {D : Scales B n} (P : D.First K) (h : B.Small K) :
    0 < P.order := by
  have hh : Tendsto K B.ranges (𝓝 0) := h.self_of_nhds
  rcases (P.nonneg (Box.bounded_of_limit hh)).eq_or_lt with he|hp
  · exfalso
    apply P.nonzero
    have hv := P.limit
    rw [← he,Scales.normalize_zero] at hv
    have : B.free.NeBot := B.hx.neBot
    exact (hv.and h).mono fun _ hx => tendsto_nhds_unique hx.1 hx.2
  exact hp

theorem Box.Axis.RootGraph.frozen_limit (h : A.RootGraph K u) (hv : B.Converges K g)
    (hg : B.Limits K g) :
    ∃ v : A.E → ℝ, AnalyticAt ℝ v A.b ∧ v A.b = A.t ∧ A.rest.Small (K ∘ A.plan (v ∘ Prod.snd)) := by
  let U := g ∘ A.read
  have he : A.read (A.b,A.t) = B.b := A.read_coords B.b
  have ha : AnalyticAt ℝ U (A.b,A.t) :=
    hg.ordinary.comp_of_eq (analyticAt_const.add (A.e.analyticAt _)) he
  obtain ⟨hz,hd⟩ := h.profile hg
  have hi : (fderiv ℝ (fun z => U (A.b,z)) A.t).IsInvertible :=
    ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hd),by
      ext; change (1:ℝ)*deriv (A.profile g) A.t = _; rw [one_mul]; rfl⟩
  have hd : (fderiv ℝ U (A.b,A.t) ∘L ContinuousLinearMap.inr ℝ A.E ℝ).IsInvertible := by
    rw [← (ha.differentiableAt.hasFDerivAt.comp A.t (hasFDerivAt_prodMk_right A.b _)).fderiv]
    exact hi
  have hc : ContDiffAt ℝ ⊤ U (A.b,A.t) := ha.contDiffAt
  let v := hc.implicitFunction top_ne_bot hd
  have ha : AnalyticAt ℝ v A.b := (hc.contDiffAt_implicitFunction top_ne_bot hd).analyticAt
  have he' : v A.b = A.t := hc.implicitFunction_apply_self top_ne_bot hd
  have ht : ∀ᶠ y in 𝓝 A.b,g (A.read (y,v y)) = 0 :=
    (hc.eventually_apply_implicitFunction top_ne_bot hd).mono fun _ h => h.trans hz
  have hr : Continuous A.read := continuous_const.add A.e.continuous
  let w := fun y => A.read (y,v y)
  have hw : Tendsto w (𝓝 A.b) (𝓝 B.b) := by
    rw [← he,← he']
    exact (hr.tendsto _).comp (tendsto_id.prodMk_nhds ha.continuousAt.tendsto)
  refine ⟨v,ha,he',?_⟩
  filter_upwards [ha.eventually_analyticAt,hw.eventually hv,ht] with y ha hv ht
  have hw : Tendsto w (𝓝 y) (𝓝 (w y)) :=
    (hr.tendsto _).comp (tendsto_id.prodMk_nhds ha.continuousAt.tendsto)
  rw [← ht]
  exact hv.comp (tendsto_fst.prodMk (hw.comp tendsto_snd))

end Hilbert16.Elimination

namespace Hilbert16.Insertion.StateGraph
open Flags Layout Elimination Complexify Box.GermRing
variable {α : Type} {D : System α} {B : Box} {G H₀ : StateGraph D B} {A : B.Axis}
  {I : StateGraph D A.rest} {u : A.rest.Scalar} {K : B.Scalar} {bg₀ : Fin (D.n+1) → ComplexSpace B.Y → ℂ}

theorem AffineAxis.residual_alternative (h : G.AffineAxis A) (hh : G.Approximates H₀ bg₀)
    (hK : K ∈ G.chart.mobile.full) (hu : A.RootGraph K u) (he : I.push =ᶠ[A.rest.nearby] G.push ∘ A.plan u) :
    ∃ (v : A.E → ℝ) (H : StateGraph D A.rest) (bg : Fin (D.n+1) → ComplexSpace A.rest.Y → ℂ),
      AnalyticAt ℝ v A.b ∧ v A.b = A.t ∧ G.Frozen H (v ∘ Prod.snd) ∧ H.Linked bg ∧
      (I.Approximates H bg ∨ ∃ P : H.W.First (K ∘ A.plan (v ∘ Prod.snd)),
        0 < P.order ∧ ¬ D.Subordinate P.order) := by
  have hK' := hh.ring_le hK
  obtain ⟨U,hU,hF⟩ := hh.linked.probe.bounded_trim (mem hK') (Box.bounded_of_limit hu.base)
  have hg := (Complex.reCLM.analyticAt _).comp
    ((hU.analytic_center.restrictScalars (𝕜 := ℝ)).comp ((incline B.Y).analyticAt _))
  have hc := hh.linked.probe.core_limit hU.core hF
  obtain ⟨v,hv,ht,hs⟩ := hu.frozen_limit hc ((hh.linked.probe.presented_differentiated hK').limits hg hc)
  obtain ⟨H,bg,_,hf,hl⟩ := h.freeze hv ht
  refine ⟨v,H,bg,hv,ht,hf,hl,?_⟩
  by_cases hp : ∀ P : H.W.First (K ∘ A.plan (v ∘ Prod.snd)),D.Subordinate P.order
  · exact .inl (h.residual_proxy hf hl hv hK hu hp he)
  push Not at hp
  obtain ⟨P,hp⟩ := hp
  exact .inr ⟨P,P.pos_of_small hs,hp⟩

end Hilbert16.Insertion.StateGraph

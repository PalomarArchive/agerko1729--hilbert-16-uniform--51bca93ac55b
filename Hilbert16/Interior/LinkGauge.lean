module

public import Hilbert16.Interior.Linearizer
public import Hilbert16.Interior.Endpoint

@[expose] public section

/-! # Removing a bounded scalar background flow by its analytic inverse -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Interior.Links
open Dulac

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {f : Q × ℝ → ℝ} {p : Q}

abbrev Site (Q : Type) := (Q × ℝ) × ℝ

structure Gauge (f : Q × ℝ → ℝ) (p : Q) where
  φ : Site Q → ℝ
  χ : Site Q → ℝ
  forward : AnalyticAt ℝ φ ((p,0),0)
  backward : AnalyticAt ℝ χ ((p,0),0)
  start : ∀ᶠ x in 𝓝 (p,(0:ℝ)), φ ((x.1,0),x.2) = x.2 ∧ χ ((x.1,0),x.2) = x.2
  right : ∀ᶠ x in 𝓝 ((p,(0:ℝ)),(0:ℝ)), φ (x.1,χ x) = x.2
  derivative : ∀ᶠ x in 𝓝 ((p,(0:ℝ)),(0:ℝ)),
    HasDerivAt (fun t => φ ((x.1.1,t),x.2)) (f (x.1.1,φ x)) x.1.2

theorem gauge [CompleteSpace Q] (h : AnalyticAt ℝ f (p,0)) : Nonempty (Gauge f p) := by
  obtain ⟨g,U,hU,δ,hδ,hg⟩ := GermFlow.analytic_local h
  let v := fun w : Site Q => ((w.1.1,w.2),w.1.2)
  let φ := g ∘ v
  let u : Site Q := ((p,0),0)
  have hv : AnalyticAt ℝ v u := ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd).prod
    (analyticAt_snd.comp analyticAt_fst)
  have hp := hg _ (mem_of_mem_nhds hU)
  have ha : AnalyticAt ℝ φ u := (hp.2 0 ⟨neg_neg_of_pos hδ,hδ⟩).1.comp_of_eq hv rfl
  have h₀ : ∀ᶠ w in 𝓝 (p,(0:ℝ)), φ ((w.1,0),w.2) = w.2 := (show ∀ᶠ w in 𝓝 (p,(0:ℝ)), w ∈ U from hU).mono fun w hw => (hg _ hw).1
  have he : (fun z => φ ((p,0),z)) =ᶠ[𝓝 (0:ℝ)] id :=
    (continuousAt_const.prodMk continuousAt_id).eventually h₀
  have hn : Root.slope φ u ≠ 0 := by rw [Root.slope,he.deriv_eq,deriv_id]; exact one_ne_zero
  obtain ⟨χ,hχ,_,hr,hl⟩ := Root.inverse ha hp.1 hn
  refine ⟨⟨φ,χ,ha,hχ,?_,hr,?_⟩⟩
  · have hk : ContinuousAt (fun w : Q × ℝ => ((w.1,(0:ℝ)),w.2)) (p,0) := by fun_prop
    filter_upwards [h₀,hk.eventually hl] with w hw he
    exact ⟨hw,by simpa [hw] using he⟩
  filter_upwards [hv.continuousAt.fst.tendsto.eventually hU,hv.continuousAt.snd.tendsto.eventually
    (Ioo_mem_nhds (neg_neg_of_pos hδ) hδ)] with w hw he
  exact ((hg _ hw).2 _ he).2

namespace Gauge
variable (H : Gauge f p)

def jac (x : Site Q) := fderiv ℝ H.φ x (0,1)

theorem analytic_jac : AnalyticAt ℝ H.jac ((p,0),0) :=
  ((ContinuousLinearMap.apply ℝ ℝ ((0,1) : Site Q)).analyticAt _).comp H.forward.fderiv

theorem initial_jac : H.jac ((p,0),0) = 1 := by
  have he : (fun z => H.φ ((p,0),z)) =ᶠ[𝓝 (0:ℝ)] id :=
    (continuousAt_const.prodMk continuousAt_id).eventually (H.start.mono fun _ h => h.1)
  have hd := H.forward.differentiableAt.hasFDerivAt.comp_hasDerivAt (0:ℝ)
    ((hasDerivAt_const _ (p,(0:ℝ))).prodMk (hasDerivAt_id' _))
  exact hd.unique ((hasDerivAt_id _).congr_of_eventuallyEq he)

structure Good (x : Site Q) : Prop where
  backward : AnalyticAt ℝ H.χ x
  right : ∀ᶠ y in 𝓝 x, H.φ (y.1,H.χ y) = y.2
  forward : AnalyticAt ℝ H.φ (x.1,H.χ x)
  active : H.jac (x.1,H.χ x) ≠ 0
  derivative : HasDerivAt (fun t => H.φ ((x.1.1,t),H.χ x)) (f (x.1.1,x.2)) x.1.2

theorem near : ∀ᶠ x in 𝓝 ((p,(0:ℝ)),(0:ℝ)), H.Good x := by
  have he : H.χ ((p,0),0) = 0 := H.start.self_of_nhds.2
  have ht := (continuousAt_fst.prodMk H.backward.continuousAt).tendsto
  rw [he] at ht
  have hh := H.analytic_jac.continuousAt.eventually_ne (show H.jac ((p,0),0) ≠ 0 by rw [H.initial_jac]; exact one_ne_zero)
  filter_upwards [H.backward.eventually_analyticAt,eventually_eventually_nhds.mpr H.right,
    ht.eventually H.forward.eventually_analyticAt,ht.eventually hh,ht.eventually H.derivative] with x h₁ h₂ h₃ h₄ h₅
  exact ⟨h₁,h₂,h₃,h₄,by simpa [h₂.self_of_nhds] using h₅⟩

end Gauge
end Hilbert16.Interior.Links

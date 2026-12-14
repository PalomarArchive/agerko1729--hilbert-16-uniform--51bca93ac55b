module

public import Hilbert16.Flags.MobileRing

@[expose] public section

/-! Recording of ordinary coordinates through parameter extension,
signed implicit restriction and insertion of a new width. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Flags Elimination Box.GermRing
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}

namespace StateGraph

def Motion (G : StateGraph D B) := ∀ p : D.box.Y →L[ℝ] ℝ, p ∘ G.state ∈ G.chart.mobile.full

lemma Motion.recording (h : G.Motion) : G.Recording G.chart.mobile :=
  ⟨h,G.chart.mobile_operations,fun e => Chart.mobile_power (C := G.chart) e⟩

lemma Motion.recorded (h : G.Motion) : G.Recorded := fun _ => Chart.mobile_le_universal (h _)

theorem Motion.composition {I : Type} [Fintype I] (h : G.Motion) {s : I → Exponent (D.n+1)} (hs : ∀ i, 0 < s i)
    {g : B.Y × (I → ℝ) → ℝ} (hg : AnalyticAt ℝ g (B.b,0)) :
    g ∘ G.W.args s ∈ G.chart.mobile.full := by
  have ht := G.W.args_limit G.scales_analytic hs
  refine Operates.apply (R := G.chart.mobile.complete) (Operates.complete G.chart.mobile_operations) (fun p => ?_) ht hg
  let p₁ := p.comp (ContinuousLinearMap.inl ℝ B.Y (I → ℝ))
  let p₂ := p.comp (ContinuousLinearMap.inr ℝ B.Y (I → ℝ))
  have h₁ := Chart.mobile_ordinary (C := G.chart) (p₁.analyticAt _)
  have h₂ : p₂ ∘ (Prod.snd ∘ G.W.args s) ∈ G.chart.mobile.full :=
    operation G.chart.mobile_operations (fun i => h.recording.monomial (s i))
      (continuous_snd.continuousAt.tendsto.comp ht) (p₂.analyticAt _)
  refine Box.GermRing.congr (G.chart.mobile.full.add_mem h₁ h₂) (.of_forall fun w => ?_)
  change p ((G.W.args s w).1,0) + p (0,(G.W.args s w).2) = p (G.W.args s w)
  rw [← map_add]
  simp

theorem Motion.regular (h : G.Motion) {f : B.Scalar} (hf : G.W.Regular f) : f ∈ G.chart.mobile.full := by
  obtain ⟨P,I,hP,hI,A,t,ht,he⟩ := hf
  refine Box.GermRing.congr ?_ he
  rw [Scales.generated_eq_sum]
  exact G.chart.mobile.full.sum_mem (fun i _ => G.chart.mobile.full.mul_mem
    (h.recording.monomial _) (h.composition A.pos (ht i)))

end StateGraph

lemma Parameter.mobile (P : Parameter) (G : StateGraph D B) {f : B.Scalar} (hf : f ∈ G.chart.mobile.full) :
    f ∘ P.old B ∈ (P.graph G).chart.mobile.full := (P.cover G).mobile_linear hf

theorem GraphLift.mobile {w} (P : GraphLift G w) {f : B.Scalar} (hf : f ∈ G.chart.mobile.full) :
    f ∘ P.old ∈ P.graph.chart.mobile.full := P.cover.mobile_linear hf

lemma StateGraph.motion_initial (ht : D.Total) : (StateGraph.initial D ht).Motion :=
  fun p => (StateGraph.initial D ht).chart.mobile_ordinary (p.analyticAt _)

lemma StateGraph.Motion.sub (h : G.Motion) (σ : ℕ → ℕ) (hs : StrictMono σ) : (G.sub σ hs).Motion := by
  intro p
  change p ∘ G.state ∈ (G.chart.sub σ hs).mobile.full
  rw [Chart.mobile_sub]
  exact h p

lemma Parameter.motion (P : Parameter) (h : G.Motion) : (P.graph G).Motion :=
  fun p => P.mobile G (h p)

lemma StateGraph.Motion.restrict {E : Box} {H : StateGraph D E} {e : E.X × E.Y → B.X × B.Y}
    (h : G.Motion) (he : H.push =ᶠ[E.nearby] G.push ∘ e)
    (hp : ∀ f ∈ G.chart.mobile.full, f ∘ e ∈ H.chart.mobile.full) : H.Motion :=
  fun p => Box.GermRing.congr (hp _ (h p)) (he.symm.fun_comp (p ∘ Prod.snd))

theorem GraphLift.motion {w} (P : GraphLift G w) (h : G.Motion) : P.graph.Motion := by
  intro p
  let q := p.comp P.T.add.fill
  let u := q.comp (ContinuousLinearMap.inl ℝ D.box.Y P.T.add.Extra)
  let v := q.comp (ContinuousLinearMap.inr ℝ D.box.Y P.T.add.Extra)
  let y := v.comp (ContinuousLinearMap.snd ℝ B.Y P.T.add.Extra)
  have hu := P.mobile (h u)
  have hv := P.graph.chart.mobile_ordinary (y.analyticAt _)
  refine Box.GermRing.congr (P.graph.chart.mobile.full.add_mem hu hv) (.of_forall fun z => ?_)
  change q (G.state (P.old z),0) + q (0,z.2.2) = q (G.state (P.old z),z.2.2)
  rw [← map_add]
  simp

theorem GraphLift.mobile_width {L : HitFloor} (P : GraphLift G (Reexpansion.clock L)) (h : G.Motion) :
    P.liftWidth ∈ P.graph.chart.mobile.full :=
  (P.motion h).recording.exponential (P.E.W.forms.neg_mem P.T.log_form)

end Hilbert16.Insertion

namespace Hilbert16.Interior.Bridge
open Elimination Insertion Flags
variable {n : ℕ} {z : ℕ → Fin n → ℝ} (C : Flagged z)

abbrev mobileRing := (baseGraph C).chart.mobile.full

theorem regular_mobileRing {f : C.box.Scalar} (h : C.weights.Regular f) : f ∈ mobileRing C := by
  rw [← base_weight] at h
  exact (StateGraph.motion_initial (System.total_start C)).regular h

def mobileRings : Rings := ⟨@mobileRing,@regular_mobileRing⟩

end Hilbert16.Interior.Bridge


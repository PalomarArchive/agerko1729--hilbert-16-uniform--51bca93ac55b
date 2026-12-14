module

public import Hilbert16.Flags.RecordedState
public import Hilbert16.Flags.Intrinsic.Restrict

@[expose] public section

/-! Recording of ordinary coordinates through parameter extension,
signed implicit restriction and insertion of a new width. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Flags Elimination Box.GermRing
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}

namespace StateGraph

def Carries (G : StateGraph D B) := ∀ p : D.box.Y →L[ℝ] ℝ, p ∘ G.state ∈ G.chart.generated.full

lemma Carries.recording (h : G.Carries) : G.Recording G.chart.generated :=
  ⟨h,G.chart.generates.operates,fun e => G.chart.generates.powers e⟩

theorem Carries.composition {I : Type} [Fintype I] (h : G.Carries) {s : I → Exponent (D.n+1)} (hs : ∀ i, 0 < s i)
    {g : B.Y × (I → ℝ) → ℝ} (hg : AnalyticAt ℝ g (B.b,0)) :
    g ∘ G.W.args s ∈ G.chart.generated.full := by
  have ht := G.W.args_limit G.scales_analytic hs
  refine Operates.apply (R := G.chart.generated.complete) (Operates.complete G.chart.generates.operates) (fun p => ?_) ht hg
  let p₁ := p.comp (ContinuousLinearMap.inl ℝ B.Y (I → ℝ))
  let p₂ := p.comp (ContinuousLinearMap.inr ℝ B.Y (I → ℝ))
  have h₁ := G.chart.generates.read (p₁.analyticAt _)
  have h₂ : p₂ ∘ (Prod.snd ∘ G.W.args s) ∈ G.chart.generated.full :=
    operation G.chart.generates.operates (fun i => h.recording.monomial (s i))
      (continuous_snd.continuousAt.tendsto.comp ht) (p₂.analyticAt _)
  refine Box.GermRing.congr (G.chart.generated.full.add_mem h₁ h₂) (.of_forall fun w => ?_)
  change p ((G.W.args s w).1,0) + p (0,(G.W.args s w).2) = p (G.W.args s w)
  rw [← map_add]
  simp

theorem Carries.regular (h : G.Carries) {f : B.Scalar} (hf : G.W.Regular f) : f ∈ G.chart.generated.full := by
  obtain ⟨P,I,hP,hI,A,t,ht,he⟩ := hf
  refine Box.GermRing.congr ?_ he
  rw [Scales.generated_eq_sum]
  exact G.chart.generated.full.sum_mem (fun i _ => G.chart.generated.full.mul_mem
    (h.recording.monomial _) (h.composition A.pos (ht i)))

end StateGraph

lemma StateGraph.carries_initial (ht : D.Total) (s : Set D.box.Scalar) : ((StateGraph.initial D ht).mark s).Carries :=
  fun p => ((StateGraph.initial D ht).mark s).chart.generates.read (p.analyticAt _)

lemma StateGraph.Carries.sub (h : G.Carries) (σ : ℕ → ℕ) (hs : StrictMono σ) : (G.sub σ hs).Carries := by
  intro p
  change p ∘ G.state ∈ (G.chart.sub σ hs).generated.full
  rw [Chart.generated_sub]
  exact h p

lemma Parameter.carries (P : Parameter) (h : G.Carries) : (P.graph G).Carries :=
  fun p => P.generated G (h p)

lemma StateGraph.Carries.restrict {E : Box} {H : StateGraph D E} {e : E.X × E.Y → B.X × B.Y}
    (h : G.Carries) (he : H.push =ᶠ[E.nearby] G.push ∘ e)
    (hp : ∀ f ∈ G.chart.generated.full, f ∘ e ∈ H.chart.generated.full) : H.Carries :=
  fun p => Box.GermRing.congr (hp _ (h p)) (he.symm.fun_comp (p ∘ Prod.snd))

theorem GraphLift.carries {w} (P : GraphLift G w) (h : G.Carries) : P.graph.Carries := by
  intro p
  let q := p.comp P.T.add.fill
  let u := q.comp (ContinuousLinearMap.inl ℝ D.box.Y P.T.add.Extra)
  let v := q.comp (ContinuousLinearMap.inr ℝ D.box.Y P.T.add.Extra)
  let y := v.comp (ContinuousLinearMap.snd ℝ B.Y P.T.add.Extra)
  have hu := P.generated (h u)
  have hv := P.graph.chart.generates.read (y.analyticAt _)
  refine Box.GermRing.congr (P.graph.chart.generated.full.add_mem hu hv) (.of_forall fun z => ?_)
  change q (G.state (P.old z),0) + q (0,z.2.2) = q (G.state (P.old z),z.2.2)
  rw [← map_add]
  simp

theorem GraphLift.generated_width {L : HitFloor} (P : GraphLift G (Reexpansion.clock L)) (h : G.Carries) :
    P.liftWidth ∈ P.graph.chart.generated.full :=
  (P.carries h).recording.exponential (P.E.W.forms.neg_mem P.T.log_form)

end Hilbert16.Insertion


module

public import Hilbert16.Flags.FreeSpan
public import Hilbert16.Flags.SlopeContradiction

@[expose] public section

/-! The tested representation on a horizontal segment agrees
locally with the chart representation, even when the auxiliary
state away from the tested segments has no regularity. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Transfer Elimination Complexify
variable {α : Type} {D : System α} {B : Box} (G : StateGraph D B) (v : B.X)

def spanRead (U : Tree D.n (ComplexSpace B.Y) (D.n+1)) (w : B.X × B.Y) (t : ℝ) :=
  (U.root (G.spanPoint v (w,t))).re

def spanPower (e : Exponent (D.n+1)) (w : B.X × B.Y) (t : ℝ) := D.W.monomial e (G.span v (w,t))

lemma analytic_span (w : B.X × B.Y) (t : ℝ) : AnalyticAt ℝ (fun t => G.span v (w,t)) t := by
  have ht : AnalyticAt ℝ (fun t : ℝ => w.1 + t • v) t :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  exact ((G.free.analyticAt _).comp ht).prod (analyticAt_const (v := G.state w))

lemma analytic_spanPoint (w : B.X × B.Y) (t : ℝ) : AnalyticAt ℝ (fun t => G.spanPoint v (w,t)) t := by
  change AnalyticAt ℝ (fun t => (fun i : Fin (D.n+1) => (D.node i.rev.rev (G.span v (w,t)):ℂ),incline B.Y w.2)) t
  refine (AnalyticAt.pi fun i : Fin (D.n+1) => ?_).prod analyticAt_const
  exact (Complex.ofRealCLM.analyticAt _).comp (((D.spec i.rev.rev).1 _).comp (G.analytic_span v w t))

lemma analytic_spanPower (e : Exponent (D.n+1)) (w : B.X × B.Y) (t : ℝ) :
    AnalyticAt ℝ (G.spanPower v e w) t :=
  (D.W.analytic_monomial (fun i => (D.spec i.rev).1 _) e).comp (G.analytic_span v w t)

lemma deriv_horizontal (w : B.X × B.Y) (t : ℝ) : HasDerivAt (horizontal v w) (v,0) t := by
  have he : horizontal v w = fun t => w + t • (v,0) := by ext <;> simp [horizontal]
  rw [he]
  simpa only [one_smul,id_eq] using (((hasDerivAt_id t).smul_const ((v,0) : B.X × B.Y)).const_add w)

lemma horizontal_zero (w : B.X × B.Y) : Tendsto (horizontal v w) (𝓝 0) (𝓝 w) := by
  have ht := (deriv_horizontal v w 0).continuousAt.tendsto
  rwa [show horizontal v w 0 = w by simp [horizontal]] at ht

variable {G} {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ} (h : G.Linked bg)
  {U : Tree D.n (ComplexSpace B.Y) (D.n+1)} {f : B.Scalar}
include h

lemma Linked.span_eq : ∀ᶠ w in B.ranges, ∀ᶠ t in 𝓝 (0:ℝ),
    G.spanPoint v (w,t) = G.pointAt (incline B.Y) Prod.snd (horizontal v w t) := by
  filter_upwards [eventually_bind.mp h.agrees] with w hw
  filter_upwards [(horizontal_zero v w).eventually hw] with t ht
  have he (i) (hi : D.M.dep i) : D.bg i (G.state w) = D.bg i (G.state (horizontal v w t)) :=
    Complex.ofReal_injective ((hw.self_of_nhds _ hi).symm.trans (ht _ hi))
  refine Prod.ext (funext fun i => ?_) rfl
  exact congrArg Complex.ofReal (System.same_nodes (p := G.span v (w,t))
    (q := G.push (horizontal v w t)) rfl he i.rev.rev)

lemma Linked.span_power_eq (e : Exponent (D.n+1)) :
    ∀ᶠ w in B.ranges,G.spanPower v e w =ᶠ[𝓝 0] G.W.monomial e ∘ horizontal v w := by
  filter_upwards [h.span_eq v] with w hw
  filter_upwards [hw] with t ht
  have he (i) : D.W.Z i (G.span v (w,t)) = G.W.Z i (horizontal v w t) := by
    have ha := Complex.ofReal_injective (congrFun (congrArg Prod.fst ht) i.rev)
    change D.W.Z i.rev.rev _ = G.W.Z i.rev.rev _ at ha
    rwa [Fin.rev_rev] at ha
  simp only [spanPower,comp_apply,Scales.monomial,Scales.charge,Finset.sum_apply,Pi.smul_apply,he]

lemma Linked.span_read_eq (he : U.root ∘ G.pointAt (incline B.Y) Prod.snd =ᶠ[B.nearby] Complex.ofReal ∘ f) :
    ∀ᶠ w in B.ranges, G.spanRead v U w =ᶠ[𝓝 0] f ∘ horizontal v w := by
  filter_upwards [h.span_eq v,eventually_bind.mp he] with w hw he
  filter_upwards [hw,(horizontal_zero v w).eventually he] with t ht he
  rw [spanRead,ht]
  exact congrArg Complex.re he

lemma Linked.span_limit (hu : D.M.LocalResolved bg (incline B.Y B.b) U) :
    ∀ᶠ y in 𝓝 B.b, (∀ᶠ w in alongFree B y, AnalyticAt ℝ (G.spanRead v U w.1) w.2) ∧
      Tendsto (uncurry (G.spanRead v U)) (alongFree B y) (𝓝 (U.centerValue (incline B.Y y)).re) := by
  filter_upwards [h.span_interior v,((incline B.Y).continuous.tendsto _).eventually hu.core] with y ht hu
  refine ⟨?_,Complex.continuous_re.continuousAt.tendsto.comp (hu.2.2.comp ht)⟩
  filter_upwards [ht.eventually hu.2.1] with w ha
  exact (Complex.reCLM.analyticAt _).comp ((ha.restrictScalars (𝕜 := ℝ)).comp_of_eq (G.analytic_spanPoint v w.1 w.2) rfl)

lemma Linked.span_derivative {V : Tree D.n (ComplexSpace B.Y) (D.n+1)} {e : Exponent (D.n+1)}
    (ha : ∀ᶠ w in B.nearby, AnalyticAt ℝ f w)
    (he : U.root ∘ G.pointAt (incline B.Y) Prod.snd =ᶠ[B.nearby] Complex.ofReal ∘ f)
    (hf : V.root ∘ G.pointAt (incline B.Y) Prod.snd =ᶠ[B.nearby]
      Complex.ofReal ∘ G.W.normalize e (Scales.diff f (v,0))) :
    ∀ᶠ w in B.ranges,deriv (G.spanRead v U w) =ᶠ[𝓝 0] G.spanPower v e w * G.spanRead v V w := by
  filter_upwards [h.span_read_eq v he,h.span_read_eq v hf,h.span_power_eq v e,eventually_bind.mp ha] with w hu hv hp ha
  filter_upwards [hu.deriv,hv,hp,(horizontal_zero v w).eventually ha] with t hu hv hp ha
  have ht := (ha.differentiableAt.hasFDerivAt.comp_hasDerivAt t (deriv_horizontal v w t)).deriv
  rw [hu,ht,Pi.mul_apply,hv,hp,comp_apply,comp_apply,Scales.normalize,Pi.div_apply,mul_div_cancel₀ _ (G.W.pos _ _).ne']
  rfl

end Hilbert16.Insertion.StateGraph



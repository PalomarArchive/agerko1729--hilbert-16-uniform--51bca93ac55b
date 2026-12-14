module

public import Hilbert16.Flags.Intrinsic.ImplicitJet
public import Hilbert16.Flags.Intrinsic.RealGerm

@[expose] public section

/-! A single complex-valued choice agrees with the real
implicit graph and is jointly holomorphic near every late
sample, without a uniform complex radius. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.ImplicitJet
variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  (e : X →L[ℝ] E) (p : E →L[ℝ] X) {F : E × ℂ → ℂ} {x : X} {t b : ℝ}

def reField (F : E × ℂ → ℂ) (q : X × ℝ) := (F (e q.1,q.2)).re

def complexRoot (b : ℝ) (F : E × ℂ → ℂ) :=
  chooseRoot F (Complex.ofReal ∘ realRoot b (reField e F) ∘ p)

omit [CompleteSpace X] [CompleteSpace E] in
lemma real_analytic (h : AnalyticAt ℂ F (e x,t)) : AnalyticAt ℝ (reField e F) (x,t) := by
  let J := e.prodMap Complex.ofRealCLM
  exact (Complex.reCLM.analyticAt _).comp ((h.restrictScalars (𝕜:=ℝ)).comp_of_eq (J.analyticAt (x,t)) rfl)

omit [CompleteSpace X] [CompleteSpace E] [IsScalarTower ℝ ℂ E] in
lemma real_vertical (h : AnalyticAt ℂ F (e x,t)) :
    verticalD (reField e F) (x,t) = (verticalD F (e x,t)).re := by
  have hg : AnalyticAt ℂ (fun z => F (e x,z)) t := h.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  exact hg.differentiableAt.hasDerivAt.real_of_complex.deriv

structure RealAlong (F : E × ℂ → ℂ) (e : X →L[ℝ] E) (x : X) (t : ℝ) : Prop where
  hol : AnalyticAt ℂ F (e x,t)
  real : ∀ᶠ q in 𝓝 (x,t), (F (e q.1,q.2)).im = 0

omit [CompleteSpace X] [IsScalarTower ℝ ℂ E] in
theorem lifted (he : p (e x) = x) (hF : RealAlong F e x t) (hd : verticalD F (e x,t) ≠ 0)
    (hr : Branch (reField e F) x t (realRoot b (reField e F))) :
    Branch F (e x) t (complexRoot e p b F) ∧
      complexRoot e p b F ∘ e =ᶠ[𝓝 x] Complex.ofReal ∘ realRoot b (reField e F) := by
  let r := realRoot b (reField e F)
  have ht : Tendsto r (𝓝 x) (𝓝 t) := hr.value ▸ hr.analytic.continuousAt.tendsto
  have hr' : ∀ᶠ q in 𝓝 x,F (e q,r q) = 0 :=
    (hr.zero.and ((tendsto_id.prodMk_nhds ht).eventually hF.real)).mono fun _ h => Complex.ext h.1 h.2
  have hz : F (e x,t) = 0 := by rw [← hr.value];exact hr'.self_of_nhds
  obtain ⟨g,hg⟩ := regular hF.hol hz hd
  have hc := ((Complex.continuous_ofReal.continuousAt.comp hr.analytic.continuousAt).comp_of_eq
    p.continuous.continuousAt he)
  have hv : (Complex.ofReal ∘ r ∘ p) (e x) = t := by rw [comp_apply,comp_apply,he,show r x = t from hr.value]
  have h : Branch F (e x) t (complexRoot e p b F) := hg.nearest hc hv
  have hu := (e.continuous.tendsto x).prodMk_nhds ((Complex.continuous_ofReal.tendsto _).comp ht)
  exact ⟨h,((hu.eventually h.unique).and hr').mono fun _ h => h.1.mp h.2⟩

variable {α : Type} {l : Filter α} {a : α → X} {c : ℝ} {f : α → E × ℂ → ℂ}

theorem complex_branch (he : ∀ x,p (e x) = x) (hc : c ≠ 0)
    (ha : ∀ᶠ q in l ×ˢ 𝓝 b,RealAlong (f q.1) e (a q.1) q.2)
    (hd : Tendsto (fun q : α × ℝ => verticalD (f q.1) (e (a q.1),q.2)) (l ×ˢ 𝓝 b) (𝓝 (c:ℂ)))
    (hz : Tendsto (fun i => f i (e (a i),b)) l (𝓝 0)) :
    let r := fun i => realRoot b (reField e (f i))
    let g := fun i => complexRoot e p b (f i)
    Tendsto (fun i => r i (a i)) l (𝓝 b) ∧
      (∀ᶠ i in l,Branch (f i) (e (a i)) (r i (a i)) (g i) ∧
        g i ∘ e =ᶠ[𝓝 (a i)] Complex.ofReal ∘ r i) ∧
      ∀ᶠ q in l ×ˢ 𝓝 b, f q.1 (e (a q.1),q.2) = 0 → q.2 = r q.1 (a q.1) := by
  have h₁ : Tendsto (fun q : α × ℝ => verticalD (reField e (f q.1)) (a q.1,q.2)) (l ×ˢ 𝓝 b) (𝓝 c) :=
    ((Complex.continuous_re.tendsto _).comp hd).congr' (ha.mono fun _ h => (real_vertical e h.hol).symm)
  obtain ⟨ht,hr,hu⟩ := real_branch (f:=fun i => reField e (f i)) hc (ha.mono fun _ h => real_analytic e h.hol)
    h₁ ((Complex.continuous_re.tendsto _).comp hz)
  refine ⟨ht,?_,hu.mono (fun _ h he => h (congrArg Complex.re he))⟩
  have hh := tendsto_id.prodMk ht
  filter_upwards [hr,hh.eventually ha,(hd.comp hh).eventually (eventually_ne_nhds (Complex.ofReal_ne_zero.mpr hc))]
    with i hr ha hd
  exact lifted e p (he _) ha hd hr

end Hilbert16.Flags.ImplicitJet

module

public import Hilbert16.Flags.Intrinsic.SolveBlur
public import Hilbert16.Flags.Intrinsic.Slope
public import Hilbert16.Insertion.JetCore

@[expose] public section

/-! Bounded represented fields have bounded jets on a real
displacement of the free coordinates, independently of the
analytic representative used for each derivative. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Elimination Box.GermRing
variable {B : Box} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {R : B.GermRing} {f : B.X × B.Y → Y}

structure Blurred (R : B.GermRing) (f : B.X × B.Y → Y) : Prop where
  analytic : ∀ᶠ q in B.blurred,AnalyticAt ℝ f q
  full : ∀ p : Y →L[ℝ] ℝ,p ∘ f ∈ R.full
  bounded : ∀ p : Y →L[ℝ] ℝ,B.BoundedValues (p ∘ f)

lemma Blurred.mk_of {k : B.X × B.Y → Y} (hf : ∀ p : Y →L[ℝ] ℝ,p ∘ f ∈ R.full)
    {c : Y} (ht : Tendsto f B.ranges (𝓝 c)) (ha : ∀ᶠ q in B.blurred,AnalyticAt ℝ k q)
    (he : k =ᶠ[B.nearby] f) : Blurred R k where
  analytic := ha
  full p := Box.GermRing.congr (hf p) (he.symm.fun_comp p)
  bounded p := Box.bounded_of_limit ((p.continuous.tendsto _).comp (ht.congr' (he.symm.filter_mono B.ranges_le_nearby)))

variable {α : Type} {D : System α} {G : StateGraph D B} (h : G.Reports R)
  (ho : ∀ g : B.Y → ℝ,AnalyticAt ℝ g B.b → g ∘ Prod.snd ∈ R.full)
  (hs : ∀ p : D.box.Y →L[ℝ] ℝ,p ∘ G.state ∈ R.full)
  [FiniteDimensional ℝ Y] (hf : Blurred R f)
include h hf

lemma Reports.blurred_limit : ∃ c,Tendsto f B.blurred (𝓝 c) := by
  let b := Module.finBasis ℝ Y
  let p := fun i => (b.coord i).toContinuousLinearMap
  have he (i) : ∃ c,Tendsto (p i ∘ f) B.blurred (𝓝 c) := by
    obtain ⟨g,_,hg⟩ := (h.asymptotic (hf.full _)).bounded (hf.bounded (p i))
    exact ⟨_,h.limit_blur (hf.full _) hg.self_of_nhds (hf.analytic.mono fun _ hz => ((p i).analyticAt _).comp hz) .rfl⟩
  choose c hc using he
  refine ⟨∑ i, c i • b i,(tendsto_finsetSum _ (fun i _ => (hc i).smul_const (b i))).congr' ?_⟩
  exact .of_forall fun x => b.sum_repr _

include ho hs
lemma Reports.blurred_derivative : Blurred R (fderiv ℝ f) := by
  let X := B.X × B.Y
  let b := Module.finBasis ℝ X
  let a := fun i => ContinuousLinearMap.smulRightL ℝ X Y (b.coord i).toContinuousLinearMap
  have he (q : (X →L[ℝ] Y) →L[ℝ] ℝ) :
      (∑ i,Scales.diff ((q.comp (a i)) ∘ f) (b i)) =ᶠ[B.blurred] q ∘ fderiv ℝ f := by
    filter_upwards [hf.analytic] with x hx
    have ht : fderiv ℝ f x = ∑ i, a i (fderiv ℝ f x (b i)) := by
      apply ContinuousLinearMap.ext
      intro v
      rw [sum_apply]
      change fderiv ℝ f x v = ∑ i, b.repr v i • fderiv ℝ f x (b i)
      simp only [← map_smul,← map_sum,b.sum_repr]
    rw [comp_apply,ht,map_sum,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    exact DFunLike.congr_fun ((q.comp (a i)).hasFDerivAt.comp x hx.differentiableAt.hasFDerivAt).fderiv _
  refine ⟨hf.analytic.mono (fun _ hx => hx.fderiv),fun p => ?_,fun p => ?_⟩
  · exact Box.GermRing.congr (R.full.sum_mem (fun _ _ => partials (hf.full _) _)) ((he p).filter_mono B.nearby_le_blurred)
  choose c hc using fun i => h.partial_limit ho hs (hf.full (p.comp (a i))) (hf.bounded _) (b i)
  have ht := tendsto_finsetSum Finset.univ (fun i _ => hc i)
  exact Box.bounded_of_limit (ht.congr' (((he p).filter_mono B.ranges_le_blurred).mono fun _ hx => by simpa only [Finset.sum_apply] using hx))

theorem Reports.blurred_core : Core B.blurred f := by
  refine ⟨hf.analytic,?_⟩
  intro k
  induction k generalizing Y with
  | zero =>
    obtain ⟨c,hc⟩ := h.blurred_limit hf
    exact ⟨‖c‖+1,by simpa only [norm_iteratedFDeriv_zero] using hc.norm.eventually_le_const (lt_add_one _)⟩
  | succ k ih =>
    simpa only [norm_iteratedFDeriv_fderiv] using ih (h.blurred_derivative ho hs hf)

end Hilbert16.Insertion.StateGraph

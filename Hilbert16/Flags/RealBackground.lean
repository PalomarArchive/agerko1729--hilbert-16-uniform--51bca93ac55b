module

public import Hilbert16.Flags.TotallyReal
public import Hilbert16.Flags.TestTangentLimit
public import Mathlib.Analysis.Calculus.Deriv.Star

@[expose] public section

/-! Reality of the linked ordinary backgrounds
gives reflection symmetry of their holomorphic germs. -/

noncomputable section
open Function Set Filter Topology Metric
open scoped ComplexConjugate
namespace Hilbert16.Flags.Complexify
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma reflection_line {w : ComplexSpace E} {t : ℂ} : line E w (conj t) = conj ∘ line E w t := by
  ext i
  simp [line,incline]

theorem reflection {y : E} {F : ComplexSpace E → ℂ}
    (hf : AnalyticAt ℂ F (incline E y)) (he : ∀ᶠ a in 𝓝 y,F (incline E a) = conj (F (incline E a))) :
    ∀ᶠ w in 𝓝 (incline E y),F (conj ∘ w) = conj (F w) := by
  have hc : Continuous (uncurry (line E)) := by unfold uncurry line; fun_prop
  have hr : ∀ᶠ w in 𝓝 (incline E y), ∀ t ∈ closedBall (0:ℂ) 2, AnalyticAt ℂ F (line E w t) := by
    refine Transfer.CompactJet.uniform (closedBall (0:ℂ) 2) (fun t _ => ?_)
    have ht := (hc.tendsto (incline E y,t))
    simp only [uncurry,line,project_re,project_im,map_zero,smul_zero,add_zero] at ht
    exact ht.eventually hf.eventually_analyticAt
  have ht := (project E Complex.reCLM).continuous.tendsto (incline E y)
  rw [project_re] at ht
  filter_upwards [hr,ht.eventually (eventually_eventually_nhds.mpr he)] with w hw ht
  let g := F ∘ line E w
  have ha : AnalyticOnNhd ℂ g (ball 0 2) := fun _ hu =>
    (hw _ (ball_subset_closedBall hu)).comp_of_eq (analyticAt_const.add (analyticAt_id.smul analyticAt_const)) rfl
  let P := fun t : ℝ => project E Complex.reCLM w + t • project E Complex.imCLM w
  have hh : Tendsto P (𝓝 0) (𝓝 (project E Complex.reCLM w)) := by
    have hp : Continuous P := continuous_const.add (continuous_id.smul continuous_const)
    simpa [P] using hp.tendsto 0
  let f := conj ∘ g ∘ conj
  have hd : DifferentiableOn ℂ f (ball 0 2) := by
    intro t ht
    have hq : conj t ∈ ball 0 2 := by simpa using ht
    have hs := (ha _ hq).differentiableAt.conj_conj
    rw [Complex.conj_conj] at hs
    exact hs.differentiableWithinAt
  have hb : AnalyticOnNhd ℂ f (ball 0 2) := fun _ h => hd.analyticAt (isOpen_ball.mem_nhds h)
  have hz : ∀ᶠ t : ℝ in 𝓝 0, g t = f t := by
    filter_upwards [hh.eventually ht] with t ht
    simp only [f,g,comp_apply,Complex.conj_ofReal,line_real]
    exact ht
  have hi : Tendsto Complex.ofReal (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      Filter.Eventually.mono self_mem_nhdsWithin (fun _ ht => Complex.ofReal_ne_zero.mpr ht)⟩
  have hv : ∃ᶠ t in 𝓝[≠] (0:ℂ), g t = f t := hi.frequently ((hz.filter_mono nhdsWithin_le_nhds).frequently)
  have he := ha.eqOn_of_preconnected_of_frequently_eq hb (convex_ball _ _).isPreconnected
    (mem_ball_self (by norm_num)) hv (show conj Complex.I ∈ ball 0 2 by simp)
  simp only [g,f,comp_apply,Complex.conj_conj,reflection_line,line_I] at he
  exact he

end Hilbert16.Flags.Complexify

namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ}

theorem Linked.symmetric (h : G.Linked bg) :
    ∀ᶠ w in 𝓝 (incline B.Y B.b),∀ i,D.M.dep i → bg i (conj ∘ w) = conj (bg i w) := by
  refine eventually_all.mpr fun i => ?_
  by_cases hi : D.M.dep i
  · have hs : ∀ᶠ y in 𝓝 B.b,bg i (incline B.Y y) = conj (bg i (incline B.Y y)) := by
      filter_upwards [Box.ordinary_near (h.agrees.filter_mono B.ranges_le_nearby)] with y hy
      obtain ⟨_,he⟩ := ((B.hx.prodMk (tendsto_const_nhds (x := y))).eventually hy).exists
      have he := he i hi
      simp only [he,Complex.conj_ofReal]
    exact (reflection (h.analytic i hi) hs).mono fun _ h _ => h
  exact .of_forall fun _ hj => (hi hj).elim

end Hilbert16.Insertion.StateGraph



module

public import Hilbert16.Insertion.JetTest.Fixed
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno

@[expose] public section

/-! Analytic operations on bounded mixed jets preserve
vanishing of positive pure jets. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.JetTest
open Elimination Box
variable {D : Box} {u v : D.Scalar} {E : D.Axis}
variable {L : Set D.Axis}
variable {f : ℝ → ℝ} {x : ℝ}

def pull (u : D.Scalar) (f : ℝ → ℝ) (a : D.Y) {k : ℕ} (p : OrderedFinpartition k) (i : ℕ) :=
  iteratedDeriv p.length f (u (D.atHit i)) * ∏ j,D.sampleJet u (p.partSize j) a i

lemma sample_comp (h : Smooth D u) (hf : AnalyticAt ℝ f x) (hx : Tendsto (u ∘ D.atHit) atTop (𝓝 x)) (a : D.Y) (k : ℕ) :
    D.sampleJet (f ∘ u) k a =ᶠ[atTop] fun i => ∑ p : OrderedFinpartition k,pull u f a p i := by
  filter_upwards [h.line a,hx.eventually hf.eventually_analyticAt] with i hi hj
  have he : line u a i 0=u (D.atHit i) := sample_zero _ _ _
  have hh : AnalyticAt ℝ f (line u a i 0) := he ▸ hj
  have ht := iteratedDeriv_comp_eq_sum_orderedFinpartition (i:=k) hh.contDiffAt hi.contDiffAt le_rfl
  rw [he] at ht
  exact ht

namespace Fixed
variable (h : Fixed L u) (hf : AnalyticAt ℝ f x) (hx : Tendsto (u ∘ D.atHit) atTop (𝓝 x))
include h hf hx

lemma pull_bound {k : ℕ} (a : D.Y) (p : OrderedFinpartition k) :
    ∃ M:ℝ,∀ᶠ i in atTop,‖pull u f a p i‖ ≤ M := by
  choose M hM using fun j => h.bound (p.partSize j) a
  have hp := ((analytic_derivative hf p.length).continuousAt.tendsto.comp hx).norm
  let K := ‖iteratedDeriv p.length f x‖+1
  refine ⟨K*(∏ j,M j),?_⟩
  filter_upwards [hp.eventually_le_const (lt_add_one _),eventually_all.mpr hM] with i hi hj
  unfold pull; rw [norm_mul,norm_prod]
  exact mul_le_mul hi (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hj j))
    (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (by unfold K; positivity)

lemma pull_zero {k : ℕ} (hk : 0<k) (hE : E∈L) (p : OrderedFinpartition k) :
    Tendsto (pull u f E.dir p) atTop (𝓝 0) := by
  have hp := (analytic_derivative hf p.length).continuousAt.tendsto.comp hx
  have ht := tendsto_finsetProd Finset.univ (fun j _ => h.independent E hE _ (p.partSize_pos j))
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,zero_pow (p.length_pos hk).ne'] at ht
  have hh := hp.mul ht
  rw [mul_zero] at hh
  exact hh

theorem composition : Fixed L (f ∘ u) := by
  have ha : Smooth D (f ∘ u) := (h.smooth.and (hx.eventually hf.eventually_analyticAt)).mono
    fun _ hi => hi.2.comp_of_eq hi.1 rfl
  refine ⟨⟨ha,fun k a => ?_⟩,fun E hE k hk => ?_⟩
  · choose M hM using fun p : OrderedFinpartition k => h.pull_bound hf hx a p
    refine ⟨∑ p,M p,?_⟩
    filter_upwards [sample_comp h.smooth hf hx a k,eventually_all.mpr hM] with i hi hj
    rw [hi]; exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun p _ => hj p))
  have ht := tendsto_finsetSum Finset.univ (fun p _ => h.pull_zero hf hx hk hE p)
  rw [Finset.sum_const_zero] at ht
  exact ht.congr' (sample_comp h.smooth hf hx E.dir k).symm

omit hf in
theorem inverse (hn : x≠0) : Fixed L u⁻¹ :=
  h.composition (analyticAt_id.inv hn) hx

end Fixed
end Hilbert16.Insertion.JetTest


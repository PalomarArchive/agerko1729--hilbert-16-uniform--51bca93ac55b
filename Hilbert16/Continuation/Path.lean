module

public import Hilbert16.Clearing
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Algebra.Module.Basic

@[expose] public section

/-!
# From a vanishing tail to failure of isolation (Lemma 14.31)

Only the weighted equation must extend analytically along the path.
The graph branches need persist just near the hit. The varying free
coordinate is a function of the original tuple.
-/

noncomputable section
open Set Function Filter Topology
namespace Hilbert16.Continuation

variable {X Y Z E : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Zero E] [Zero Z]

/-- Local uniqueness of the new coordinates over the hit suffices. -/
theorem lift_isolated {f : X → E} {g : Y → Z} {p : Y → X} {y : Y}
    (hc : ContinuousAt p y) (hg : g y = 0)
    (hproj : ∀ᶠ v in 𝓝 y, g v = 0 → f (p v) = 0 ∧ (p v = p y → v = y))
    (hf : p y ∈ isolatedZeros f) : y ∈ isolatedZeros g := by
  refine ⟨hg,?_⟩
  filter_upwards [hproj, hc.eventually hf.2] with v hv hv' h
  exact (hv h).2 (hv' (hv h).1)

/-- A real-analytic determination on a connected interval containing
a half-line vanishes everywhere if it vanishes eventually. -/
theorem zero_on_interval {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {I : Set ℝ} {g : ℝ → B} (hi : IsPreconnected I) (ht : I ∈ atTop)
    (ha : AnalyticOnNhd ℝ g I) (hz : ∀ᶠ t in atTop, g t = 0) :
    EqOn g (fun _ => 0) I := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hz.and ht)
  have he : g =ᶠ[𝓝 (T+1)] (fun _ => 0) :=
    (eventually_gt_nhds (lt_add_one T)).mono fun u hu => (hT _ hu.le).1
  exact ha.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const) hi
    (hT _ (lt_add_one T).le).2 he

/-- A single real hit of a recipe. The sum of squares and all its
weights may be continued on a larger interval than the graph itself. -/
structure Hit (f : X → E) (x : X) where
  interval : Set ℝ
  time : ℝ
  connected : IsPreconnected interval
  near : interval ∈ 𝓝 time
  forward : interval ∈ atTop
  path : ℝ → X
  through : path time = x
  continuous : ContinuousAt path time
  free : X → ℝ
  moves : ∀ᶠ t in 𝓝 time, time < t → free x < free (path t)
  sumSq : ℝ → ℝ
  analytic : AnalyticOnNhd ℝ sumSq interval
  equations : ∀ᶠ t in 𝓝 time, sumSq t = 0 → f (path t) = 0

theorem Hit.not_isolated {f : X → E} {x : X} (H : Hit f x)
    (hz : ∀ᶠ u in atTop, H.sumSq u = 0) : x ∉ isolatedZeros f := by
  have he := zero_on_interval H.connected H.forward H.analytic hz
  rintro ⟨_,hi⟩
  rw [← H.through] at hi
  have ht : ∀ᶠ t in 𝓝 H.time, t ≤ H.time := by
    filter_upwards [H.near,H.moves,H.equations,H.continuous.eventually hi] with t h₁ h₂ h₃ h₄
    by_contra! h
    have hh := h₂ h
    rw [h₄ (h₃ (he h₁)),H.through] at hh
    exact lt_irrefl _ hh
  obtain ⟨t,ht,ht'⟩ := ht.exists_gt
  exact ht.not_ge ht'

/-- Nonvanishing weights can be used to remove pole factors without
changing the zero set, before or after applying the test. -/
theorem weighted_squares {ι : Type*} [Fintype ι] (m v : ι → ℝ) (hm : ∀ i, m i ≠ 0) :
    (∑ i, (m i * v i)^2) = 0 ↔ v = 0 := by
  constructor
  · intro h
    have h' := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ Finset.univ) => sq_nonneg (m i * v i))).mp h
    ext i
    exact (mul_eq_zero.mp (sq_eq_zero_iff.mp (h' i (Finset.mem_univ _)))).resolve_left (hm i)
  · rintro rfl
    simp

section SlowReturn

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- The ordinary inputs along the test (14.16). -/
def slow (a b : A) (δ s t : ℝ) : A := b + Real.exp (-δ*(t-s)) • (a-b)

@[simp] theorem slow_hit (a b : A) (δ s : ℝ) : slow a b δ s s = a := by
  simp [slow]

theorem slow_analytic (a b : A) (δ s t : ℝ) : AnalyticAt ℝ (slow a b δ s) t :=
  analyticAt_const.add (((analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).rexp).smul
    analyticAt_const)

theorem slow_tendsto (a b : A) {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    Tendsto (slow a b δ s) atTop (𝓝 b) := by
  have h : Tendsto (fun t : ℝ => -δ*(t-s)) atTop atBot :=
    (tendsto_atTop_add_const_right atTop (-s) tendsto_id).const_mul_atTop_of_neg (neg_neg_of_pos hδ)
  have hh := (Real.tendsto_exp_atBot.comp h).smul_const (a-b)
  unfold slow
  simpa using hh.const_add b

theorem slow_room (a b : A) {δ s t B : ℝ} (hδ : 0 ≤ δ) (ht : s-B ≤ t) :
    ‖slow a b δ s t - b‖ ≤ Real.exp (δ*B) * ‖a-b‖ := by
  rw [slow,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg hδ (sub_nonneg.mpr ht)]

end SlowReturn
end Hilbert16.Continuation

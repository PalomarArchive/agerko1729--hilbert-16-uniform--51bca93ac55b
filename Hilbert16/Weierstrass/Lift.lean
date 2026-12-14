module

public import Hilbert16.Weierstrass.Sequence
public import Mathlib.Analysis.Analytic.ChangeOrigin

@[expose] public section

/-!
# Analytic dependence of a bounded coefficient sequence

Separate the last variable in each homogeneous multilinear term.
A subset of the slots records where that variable is used. Halving
all the inputs pays for the sum over subsets and gives the same
lower bound on the convergence radius as the original series.
-/

open Filter Function
open scoped Topology

noncomputable section

namespace Hilbert16.Weierstrass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def part {n : ℕ} (s : Finset (Fin n)) (i : Fin n) : E × ℝ →L[ℝ] E × ℝ :=
  if i ∈ s then (ContinuousLinearMap.inr ℝ E ℝ).comp (ContinuousLinearMap.snd ℝ E ℝ)
  else (ContinuousLinearMap.inl ℝ E ℝ).comp (ContinuousLinearMap.fst ℝ E ℝ)

private theorem part_apply {n : ℕ} (s : Finset (Fin n)) (i : Fin n) (x : E × ℝ) :
    part s i x = if i ∈ s then (0,x.2) else (x.1,0) := by
  simp only [part]
  split_ifs <;> rfl

private theorem norm_part {n : ℕ} (s : Finset (Fin n)) (i : Fin n) (x : E × ℝ) :
    ‖part s i x‖ ≤ ‖x‖ := by
  rw [part_apply]
  split_ifs <;> simp [Prod.norm_def]

private def term (p : FormalMultilinearSeries ℝ (E × ℝ) ℝ) (n : ℕ) (s : Finset (Fin n)) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n => E × ℝ) B :=
  ((p n).compContinuousLinearMap (part s)).smulRight (basisVector s.card)

private theorem norm_term (p : FormalMultilinearSeries ℝ (E × ℝ) ℝ)
    (n : ℕ) (s : Finset (Fin n)) : ‖term p n s‖ ≤ ‖p n‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun x => ?_
  change ‖(p n (fun i => part s i (x i))) • basisVector s.card‖ ≤ _
  rw [norm_smul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (norm_basisVector _)).trans ?_
  refine ((p n).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => norm_part s i (x i)

private def liftSeries (p : FormalMultilinearSeries ℝ (E × ℝ) ℝ) :
    FormalMultilinearSeries ℝ (E × ℝ) B :=
  fun n => (2 : ℝ)⁻¹ ^ n • ∑ s, term p n s

private theorem radius_liftSeries (p : FormalMultilinearSeries ℝ (E × ℝ) ℝ) :
    p.radius ≤ (liftSeries p).radius := by
  refine FormalMultilinearSeries.radius_le_of_le fun n => ?_
  unfold liftSeries
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (2 : ℝ)⁻¹ ^ n * ∑ s : Finset (Fin n), ‖p n‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ fun s _ => norm_term p n s) (by positivity)
    _ = _ := by simp [Fintype.card_finset]

private theorem eval_term (p : FormalMultilinearSeries ℝ (E × ℝ) ℝ) (n : ℕ)
    (s : Finset (Fin n)) (t : ℝ) (ht : ∀ k, ev t (basisVector k) = t ^ k) (x : E × ℝ) :
    ev t (term p n s (fun _ => x)) =
      p n (s.piecewise (fun _ => (0,t * x.2)) (fun _ => (x.1,0))) := by
  let f := fun i => part s i x
  have he : s.piecewise (fun _ => (0,t * x.2)) (fun _ => (x.1,0)) =
      s.piecewise (fun i => t • f i) f := by
    funext i
    by_cases hi : i ∈ s <;> simp [Finset.piecewise, hi, f, part_apply]
  change ev t (p n f • basisVector s.card) = _
  rw [map_smul, ht, he, (p n).map_piecewise_smul]
  simp [mul_comm]

private theorem eval_liftSeries (p : FormalMultilinearSeries ℝ (E × ℝ) ℝ) (n : ℕ)
    (t : ℝ) (ht : ∀ k, ev t (basisVector k) = t ^ k) (x : E × ℝ) :
    ev t (liftSeries p n (fun _ => (2 : ℝ) • x)) = p n (fun _ => (x.1,t * x.2)) := by
  rw [(liftSeries p n).map_smul_univ]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [liftSeries, _root_.smul_apply, smul_smul, ← mul_pow,
    mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, one_smul,
    _root_.sum_apply, map_sum, eval_term p n _ t ht x]
  rw [← (p n).map_add_univ]
  congr 1
  funext i
  simp

/-- Locally, an analytic function on a product is a convergent series
in a rescaled last coordinate, with a jointly analytic family of
bounded coefficients. -/
theorem exists_lift {f : E × ℝ → ℝ} {a : E} (hf : AnalyticAt ℝ f (a,0)) :
    ∃ (r : ℝ) (b : E → B), 0 < r ∧ AnalyticAt ℝ b a ∧
      ∀ᶠ y in 𝓝 (a,0), f y = ev (y.2 / r) (b y.1) := by
  obtain ⟨p, R, hp⟩ := hf
  let q := liftSeries p
  have hq : 0 < q.radius := hp.r_pos.trans_le (hp.r_le.trans (radius_liftSeries p))
  have hs := q.hasFPowerSeriesOnBall hq
  have hsmall : ∀ᶠ r in 𝓝 (0 : ℝ), (2 : ℝ) • ((0 : E), r) ∈ Metric.eball 0 q.radius := by
    have hc : ContinuousAt (fun r : ℝ => (2 : ℝ) • ((0 : E), r)) 0 := by fun_prop
    apply hc.eventually
    change Metric.eball 0 q.radius ∈ 𝓝 ((2 : ℝ) • (0 : E × ℝ))
    rw [smul_zero]
    exact Metric.eball_mem_nhds 0 hq
  obtain ⟨r, hr, hr'⟩ := (hsmall.filter_mono nhdsWithin_le_nhds |>.and
    (show ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r from self_mem_nhdsWithin)).exists
  let w := fun x : E => (2 : ℝ) • (x - a, r)
  have hw : AnalyticAt ℝ w a := by unfold w; fun_prop
  have ha : w a ∈ Metric.eball 0 q.radius := by simpa [w] using hr
  let b := q.sum ∘ w
  refine ⟨r, b, hr', (hs.analyticAt_of_mem ha).comp hw, ?_⟩
  have hy : ∀ᶠ y : E × ℝ in 𝓝 (a,0), w y.1 ∈ Metric.eball 0 q.radius := by
    have ht : Tendsto (fun z : E × ℝ => w z.1) (𝓝 (a,0)) (𝓝 (w a)) :=
      hw.continuousAt.tendsto.comp continuousAt_fst.tendsto
    exact ht (Metric.isOpen_eball.mem_nhds ha)
  have ht : Tendsto (fun y : E × ℝ => y.2 / r) (𝓝 (a,0)) (𝓝 0) := by
    simpa [ContinuousAt] using
      (continuousAt_snd.div_const r : ContinuousAt (fun y : E × ℝ => y.2 / r) (a,0))
  filter_upwards [Metric.eball_mem_nhds (a,0) hp.r_pos, hy, ht.eventually eventually_ev]
    with y hy' hw' hev
  have hu := (ev (y.2 / r)).hasSum (hs.hasSum hw')
  rw [zero_add] at hu
  have he : (fun n => ev (y.2 / r) (q n (fun _ => w y.1))) =
      (fun n => p n (fun _ => y - (a,0))) := by
    funext n
    unfold q w
    rw [eval_liftSeries _ _ _ hev.2]
    congr 1
    funext i
    ext <;> simp [hr'.ne']
  rw [he] at hu
  exact (hp.hasSum_sub hy').unique hu

end Hilbert16.Weierstrass

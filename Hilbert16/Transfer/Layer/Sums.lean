module

public import Hilbert16.Transfer.Layer.Jets
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

@[expose] public section

/-! Normally convergent series of analytic functions are analytic
also with many complex parameters. -/

noncomputable section

namespace Hilbert16.Transfer.AnalyticSeries

open Set Filter Topology Metric
open scoped NNReal ENNReal
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

variable {I : Type*} {f : I → E → ℂ} {x : E} {r : ℝ} {M : I → ℝ}

theorem analytic (hr : 0 < r) (hm : Summable M) (h : ∀ i, Bound (f i) x r (M i)) :
    AnalyticAt ℂ (fun z => ∑' i, f i z) x := by
  let p : FormalMultilinearSeries ℂ E ℂ := fun n => ∑' i, jet (f i) x n
  let a := Real.exp 1/r
  have hp (n : ℕ) : HasSum (fun i => jet (f i) x n) (p n) :=
    ((hm.mul_left (Real.exp 1) |>.mul_right (a^n)).of_norm_bounded (fun i => (h i).jet_norm hr n)).hasSum
  have hn (n : ℕ) : ‖p n‖ ≤ (Real.exp 1*∑' i, M i)*a^n :=
    (hp n).norm_le_of_bounded ((hm.hasSum.mul_left _).mul_right _) (fun i => (h i).jet_norm hr n)
  have hr' := radius hr hn
  have hs : (0:ℝ≥0∞) < rad r := ENNReal.coe_pos.mpr (rad_pos hr)
  refine ⟨p,rad r,hr',hs,fun {y} hy => ?_⟩
  have hy' : ‖y‖ < r/Real.exp 1 := by simpa [eball_coe,rad_eq hr] using hy
  have ha : 0 ≤ a := by unfold a; positivity
  have ht : a*‖y‖ < 1 := by
    unfold a
    rw [div_mul_eq_mul_div,div_lt_one hr,mul_comm]
    exact (lt_div_iff₀ (Real.exp_pos 1)).mp hy'
  let T := fun i n => jet (f i) x n (fun _ => y)
  have hl (i) (n) : ‖T i n‖ ≤ (Real.exp 1*M i)*(a*‖y‖)^n := by
    have hv := (jet (f i) x n).le_opNorm (fun _ => y)
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hv
    rw [mul_pow,← mul_assoc]
    exact hv.trans (mul_le_mul_of_nonneg_right ((h i).jet_norm hr n) (by positivity))
  have hg : Summable (Function.uncurry T) :=
    ((hm.mul_left (Real.exp 1)).mul_of_nonneg (summable_geometric_of_lt_one (by positivity) ht)
    (fun i => mul_nonneg (Real.exp_pos _).le ((h i).nonneg hr.le)) (fun _ => by positivity)).of_norm_bounded
      (fun u => hl _ _)
  have hi (i) : ∑' n, T i n = f i (x+y) := ((h i).series hr |>.hasSum hy).tsum_eq
  have hk (n) : ∑' i, T i n = p n (fun _ => y) := by
    let L := ContinuousMultilinearMap.apply ℂ (fun _ : Fin n => E) ℂ (fun _ => y)
    exact ((hp n).map L L.continuous).tsum_eq
  have he := hg.tsum_comm
  simp only [hi,hk] at he
  rw [← he]
  exact ((p.hasFPowerSeriesOnBall (hs.trans_le hr')).hasSum (eball_subset_eball hr' hy)).summable.hasSum

theorem on_open {U : Set E} (hU : IsOpen U) (hm : Summable M) (ha : ∀ i, AnalyticOnNhd ℂ (f i) U)
    (hb : ∀ i x, x ∈ U → ‖f i x‖ ≤ M i) : AnalyticOnNhd ℂ (fun z => ∑' i, f i z) U := by
  intro x hx
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  have hk := (closedBall_subset_ball (half_lt_self hr)).trans hs
  exact analytic (half_pos hr) hm (fun i => ⟨(ha i).mono hk,fun z hz => hb i z (hk hz)⟩)

end Hilbert16.Transfer.AnalyticSeries


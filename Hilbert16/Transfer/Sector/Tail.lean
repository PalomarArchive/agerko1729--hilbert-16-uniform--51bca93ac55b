module

public import Hilbert16.Transfer.Sector.Segment
public import Mathlib.Analysis.Calculus.SmoothSeries

@[expose] public section

/-! Integration from infinity of an analytic function
with exponential decay on a family of parallel rays. -/

noncomputable section
namespace Hilbert16.Transfer.Sector
open Set Filter Topology Metric
variable {f g : ℂ → ℂ} {z w v : ℂ} {Ω : Set ℂ} {M a b t x : ℝ}

open ODE

def strip (v : ℂ) (f : ℂ → ℂ) (n : ℕ) (z : ℂ) := segment v f (path z v n)
def tail (v : ℂ) (f : ℂ → ℂ) (z : ℂ) := -∑' n,strip v f n z

structure Decay (Ω : Set ℂ) (v : ℂ) (f : ℂ → ℂ) (W : ℂ → ℝ) (a : ℝ) : Prop where
  openS : IsOpen Ω
  move : ∀ z ∈ Ω, ∀ t ≥ (0:ℝ), path z v t ∈ Ω
  hol : AnalyticOnNhd ℂ f Ω
  pos : 0 < a
  cont : ContinuousOn W Ω
  bound : ∀ z ∈ Ω, ∀ t ≥ (0:ℝ), ‖f (path z v t)‖ ≤ W z * Real.exp (-a*t)

namespace Decay
variable {W : ℂ → ℝ} (h : Decay Ω v f W a) (hz : z ∈ Ω)
include h hz

lemma weight : 0 ≤ W z := by simpa using (norm_nonneg _).trans (h.bound z hz 0 le_rfl)

omit hz in
lemma geom : HasSum (fun n : ℕ => Real.exp (-a)^n) (1-Real.exp (-a))⁻¹ :=
  hasSum_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_neg_of_pos h.pos))

lemma cost (n : ℕ) (ht : (n:ℝ) ≤ t) : ‖f (path z v t)‖ ≤ W z * Real.exp (-a)^n := by
  refine (h.bound _ hz _ ((Nat.cast_nonneg _).trans ht)).trans (mul_le_mul_of_nonneg_left ?_ (h.weight hz))
  rw [← Real.exp_nat_mul,Real.exp_le_exp,mul_comm (n:ℝ)]
  exact mul_le_mul_of_nonpos_left ht (neg_nonpos.mpr h.pos.le)

lemma regular (n : ℕ) (t : Time) : AnalyticAt ℂ f (path (path z v n) v t) :=
  h.hol _ (h.move _ (h.move _ hz _ (Nat.cast_nonneg _)) _ t.2.1)

lemma strip_bound (n : ℕ) : ‖strip v f n z‖ ≤ (‖v‖*W z)*Real.exp (-a)^n := by
  rw [mul_assoc]
  refine segment_bound (h.regular hz n) fun t => ?_
  rw [path_path]
  exact h.cost hz n (le_add_of_nonneg_right t.2.1)

lemma strips : Summable (fun n => strip v f n z) :=
  (h.geom.summable.mul_left _).of_norm_bounded (h.strip_bound hz)

lemma size : ‖tail v f z‖ ≤ ‖v‖*W z*(1-Real.exp (-a))⁻¹ := by
  rw [tail,norm_neg]
  exact (h.strips hz).hasSum.norm_le_of_bounded (h.geom.mul_left _) (h.strip_bound hz)

lemma strip_deriv (n : ℕ) : HasDerivAt (strip v f n) (f (path z v (n+1)) - f (path z v n)) z := by
  have he := (segment_deriv (h.regular hz n)).comp z ((hasDerivAt_id' z).add_const (v*(↑(n:ℝ):ℂ)))
  refine he.congr_deriv ?_
  rw [mul_one,← path_path,path_one]

theorem derivative : HasDerivAt (tail v f) (f z) z := by
  let b := W z + 1
  have hc := (h.cont _ hz).continuousAt (h.openS.mem_nhds hz)
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem (h.openS.mem_nhds hz)
    (hc.tendsto.eventually_le_const (lt_add_one (W z))))
  have hm := mem_ball_self (x := z) hr
  let g (n : ℕ) (w : ℂ) := f (path w v (n+1)) - f (path w v n)
  have hi : HasDerivAt (fun w => ∑' n,strip v f n w) (∑' n,g n z) z := by
    refine hasDerivAt_tsum_of_isPreconnected (h.geom.summable.mul_left (2*b)) isOpen_ball
      (convex_ball _ _).isPreconnected (fun n w hw => h.strip_deriv (hs hw).1 n) ?_ hm (h.strips hz) hm
    intro n w hw
    have hv (t : ℝ) (ht : (n:ℝ) ≤ t) : ‖f (path w v t)‖ ≤ b*Real.exp (-a)^n :=
      (h.cost (hs hw).1 _ ht).trans (mul_le_mul_of_nonneg_right (hs hw).2 (by positivity))
    exact (norm_sub_le _ _).trans ((add_le_add (hv _ (lt_add_one _).le) (hv _ le_rfl)).trans_eq (by ring))
  refine hi.neg.congr_deriv ?_
  let u (n : ℕ) := f (path z v n)
  have ho : Summable u := (h.geom.summable.mul_left _).of_norm_bounded (fun n => h.cost hz n le_rfl)
  have he : (fun n => g n z) = (fun n => u (n+1)-u n) := by funext n; simp [g,u]
  rw [he,((summable_nat_add_iff 1).mpr ho).tsum_sub ho,ho.tsum_eq_zero_add]
  simp [u]

end Decay
end Hilbert16.Transfer.Sector


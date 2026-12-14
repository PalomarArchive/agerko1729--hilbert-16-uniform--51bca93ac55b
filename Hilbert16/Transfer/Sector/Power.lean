module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Hilbert16.Transfer.Sector.Plane
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

@[expose] public section

/-! Homogeneous functions and inverse-power expansions on a
lateral sector. -/

noncomputable section
namespace Hilbert16.Transfer.Sector
open Set Filter Topology Metric
variable {f g : ℂ → ℂ} {z w v : ℂ} {Ω : Set ℂ} {M a b t x : ℝ}

variable {P : Plane} {s p q : ℝ}

def power (s : ℝ) (z : ℂ) := Complex.exp (s*Complex.log z)
@[simp] lemma power_zero (z : ℂ) : power 0 z = 1 := by simp [power]
lemma power_one (hz : z ≠ 0) : power 1 z = z := by simp [power,Complex.exp_log hz]
lemma power_add (s t : ℝ) (z : ℂ) : power (s+t) z = power s z * power t z := by
  simp [power,add_mul,Complex.exp_add]
lemma power_sub (s t : ℝ) (z : ℂ) : power (s-t) z = power s z / power t z := by
  simp [power,sub_mul,Complex.exp_sub]
lemma power_nz (s : ℝ) (z : ℂ) : power s z ≠ 0 := Complex.exp_ne_zero _
lemma power_nat (n : ℕ) (hz : z ≠ 0) : power n z = z^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ,power_add,power_one hz,ih,pow_succ]
lemma power_norm (s : ℝ) (z : ℂ) : ‖power s z‖ = Real.exp (s*Real.log ‖z‖) := by
  simp [power,Complex.norm_exp,Complex.log_re]
lemma power_hol (s : ℝ) (hz : z ∈ P.region) : AnalyticAt ℂ (power s) z :=
  (analyticAt_const.mul (analyticAt_clog (P.slit hz))).cexp
lemma power_deriv (s : ℝ) (hz : z ∈ P.region) : HasDerivAt (power s) (s*power (s-1) z) z := by
  refine (((Complex.hasDerivAt_log (P.slit hz)).const_mul (s:ℂ)).cexp).congr_deriv ?_
  rw [power_sub,power_one (P.nz hz)]
  unfold power; ring

structure Profile where
  high : ℝ
  low : ℝ
  fast : ℝ
  hpos : 0 ≤ high
  lpos : 0 ≤ low
  fpos : 0 ≤ fast

namespace Profile
variable (D : Profile)
def exp := D.high-D.low+D.fast
def size := D.high+D.low+D.fast
lemma size_pos : 0 ≤ D.size := add_nonneg (add_nonneg D.hpos D.lpos) D.fpos
lemma abs_exp : |D.exp| ≤ D.size := by
  rw [abs_le]; unfold exp size
  constructor <;> linarith [D.hpos,D.lpos,D.fpos]

def shift (k r : ℝ) := max r (k*D.high)
def heat (k r : ℝ) := D.high*Real.log (4*D.shift k r) + D.low*Real.log (2/r) + D.fast*Real.log (4*r)
def weight (k r : ℝ) := Real.exp (D.heat k r)

lemma shift_pos (k : ℝ) (hx : 0 < x) : 0 < D.shift k x := hx.trans_le (le_max_left _ _)

lemma weight_pos (k r : ℝ) : 0 < D.weight k r := Real.exp_pos _
lemma weight_cont (k : ℝ) (hx : 0 < x) : ContinuousAt (D.weight k) x := by
  have hh := D.shift_pos k hx
  unfold weight heat
  have hc : Continuous (D.shift k) := continuous_id.max continuous_const
  fun_prop (disch := positivity)

lemma power_le (k : ℝ) (hz : z ∈ P.region) : ‖power D.exp z‖ ≤ D.weight k (P.R z) := by
  have hr := zero_lt_one.trans_le (P.big hz)
  have ht := norm_pos_iff.mpr (P.nz hz)
  have hh : Real.log ‖z‖ ≤ Real.log (4*D.shift k (P.R z)) :=
    Real.log_le_log ht (hz.2.le.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)))
  have hf := Real.log_le_log ht hz.2.le
  have hl : - Real.log ‖z‖ ≤ Real.log (2/P.R z) := by
    rw [← Real.log_inv]
    apply Real.log_le_log (inv_pos.mpr ht)
    rw [← one_div,div_le_div_iff₀ ht hr,one_mul]
    exact P.sizeR z
  rw [power_norm,weight,Real.exp_le_exp]
  unfold exp heat
  linarith only [mul_le_mul_of_nonneg_left hh D.hpos,mul_le_mul_of_nonneg_left hf D.fpos,
    mul_le_mul_of_nonneg_left hl D.lpos]

lemma term_le (k : ℝ) (hz : z ∈ P.region) (i : ℕ) :
    ‖power (D.exp-i) z‖ ≤ D.weight k (P.R z)*(2/P.R z)^i := by
  have hr := zero_lt_one.trans_le (P.big hz)
  have ht := norm_pos_iff.mpr (P.nz hz)
  have hi : ‖z‖⁻¹ ≤ 2/P.R z := by
    rw [← one_div,div_le_div_iff₀ ht hr,one_mul]
    exact P.sizeR z
  rw [power_sub,power_nat _ (P.nz hz),norm_div,norm_pow,div_eq_mul_inv,← inv_pow]
  exact mul_le_mul (D.power_le k hz) (pow_le_pow_left₀ (inv_nonneg.mpr ht.le) hi _) (by positivity) (D.weight_pos _ _).le

end Profile
end Hilbert16.Transfer.Sector


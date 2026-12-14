module

public import Hilbert16.Flags.Ordinary

@[expose] public section

/-!
# Entire kernels for the interpolation of ordinary jets (§7.10)

The kernels used here are Gaussian monomials. The triangular
jet matrix and the parity on a vertical line are exact. All
derivatives have uniform bounds on every fixed strip.
-/

noncomputable section
open Filter Function Set Complex Topology
open scoped ComplexConjugate
namespace Hilbert16.Flags.Gaussian

def kernel (n : ℕ) (z : ℂ) := z^n * Complex.exp (-z^2)

def jet : ℕ → ℕ → ℂ → ℂ
  | 0,n => kernel n
  | k+1,n => fun z => n * jet k (n-1) z - 2 * jet k (n+1) z

theorem analytic (k n : ℕ) (z : ℂ) : AnalyticAt ℂ (jet k n) z := by
  induction k generalizing n with
  | zero => exact (analyticAt_id.pow _).mul ((analyticAt_id.pow _).neg.cexp)
  | succ k ih => exact (analyticAt_const.mul (ih _)).sub (analyticAt_const.mul (ih _))

theorem symmetric (k n : ℕ) (z : ℂ) : jet k n (conj z) = conj (jet k n z) := by
  induction k generalizing n with
  | zero => simp [jet,kernel,← exp_conj]
  | succ k ih => simp [jet,ih,map_ofNat]

theorem real (k n : ℕ) (x : ℝ) : ((jet k n x).re : ℂ) = jet k n x := by
  have he := congrArg Complex.im (symmetric k n x)
  rw [conj_ofReal,conj_im] at he
  apply Complex.ext
  · rfl
  simp only [ofReal_im]
  linarith

theorem deriv (k n : ℕ) (z : ℂ) : HasDerivAt (jet k n) (jet (k+1) n z) z := by
  induction k generalizing n with
  | zero =>
    have h := ((hasDerivAt_id z).pow n).mul (((hasDerivAt_id z).pow 2).neg.cexp)
    convert h using 1
    · rfl
    simp only [jet,kernel,id_eq,Pi.pow_apply,Pi.mul_apply,Pi.neg_apply,pow_succ,mul_one,Nat.reduceSub,
      Nat.cast_ofNat]
    ring
  | succ k ih => exact ((ih (n-1)).const_mul (n:ℂ)).sub ((ih (n+1)).const_mul 2)

theorem zero_above {n : ℕ} (k : ℕ) (hk : k < n) : jet k n 0 = 0 := by
  induction k generalizing n with
  | zero => simp [jet,kernel,hk.ne']
  | succ k ih => simp [jet,ih (n := n-1) (by omega),ih (n := n+1) (by omega)]

theorem diagonal (n : ℕ) : jet n n 0 = n.factorial := by
  induction n with
  | zero => simp [jet,kernel]
  | succ n ih =>
    simp [jet,ih,zero_above n (by omega : n < n+1+1),Nat.factorial_succ]

def decay (z : ℂ) := Real.exp (-‖z‖^2/2)

theorem kernel_bound (n : ℕ) {z : ℂ} {D : ℝ} (hz : |z.im| ≤ D) :
    ‖kernel n z‖ ≤ Real.exp ((n:ℝ)^2 / 2 + 2*D^2) * decay z := by
  have hp : ‖z‖^n ≤ Real.exp (n * ‖z‖) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) ((le_add_of_nonneg_right zero_le_one).trans
      (Real.add_one_le_exp _)) n
  have hi : z.im^2 ≤ D^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hz 2
  have he : ‖z‖^2 = z.re^2 + z.im^2 := by rw [Complex.sq_norm,Complex.normSq_apply]; ring
  rw [kernel,norm_mul,norm_pow,Complex.norm_exp]
  refine (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le).trans ?_
  rw [decay,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  simp only [Complex.neg_re,pow_two,Complex.mul_re]
  nlinarith only [hi,he,sq_nonneg ((n:ℝ)-‖z‖)]

theorem bound (k n : ℕ) (D : ℝ) :
    ∃ M ≥ 0, ∀ z : ℂ, |z.im| ≤ D → ‖jet k n z‖ ≤ M * decay z := by
  induction k generalizing n with
  | zero => exact ⟨_,(Real.exp_pos _).le,fun _ => kernel_bound n⟩
  | succ k ih =>
    obtain ⟨M,hM,hm⟩ := ih (n-1)
    obtain ⟨N,hN,hn⟩ := ih (n+1)
    refine ⟨n*M+2*N,by positivity,fun z hz => (norm_sub_le _ _).trans ?_⟩
    simp only [norm_mul,Complex.norm_natCast,Complex.norm_ofNat,add_mul,mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (hm z hz) (by positivity))
      (mul_le_mul_of_nonneg_left (hn z hz) (by positivity))

theorem bounded (k n : ℕ) (D : ℝ) :
    ∃ M ≥ 0, ∀ z : ℂ, |z.im| ≤ D → ‖jet k n z‖ ≤ M := by
  obtain ⟨M,hM,hm⟩ := bound k n D
  refine ⟨M,hM,fun z hz => (hm z hz).trans (mul_le_of_le_one_right hM ?_)⟩
  exact Real.exp_le_one_iff.mpr (by linarith [sq_nonneg ‖z‖])

theorem returns (k n : ℕ) : Tendsto (fun u : ℝ => jet k n u) atTop (𝓝 0) := by
  obtain ⟨M,_,hm⟩ := bound k n 0
  have hd : Tendsto (fun u : ℝ => decay u) atTop (𝓝 0) := by
    have h : Tendsto (fun u : ℝ => u^2) atTop atTop := tendsto_pow_atTop two_ne_zero
    have he := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (h.atTop_div_const (by norm_num : 0 < (2:ℝ))))
    simpa [decay,comp_def,neg_div] using he
  exact squeeze_zero_norm (fun u => hm u (by simp)) (by simpa using hd.const_mul M)

end Hilbert16.Flags.Gaussian

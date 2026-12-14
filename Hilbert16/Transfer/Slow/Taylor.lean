module

public import Hilbert16.Transfer.Slow.Residual
public import Hilbert16.Interior.ScalarJet
public import Mathlib.Analysis.Complex.TaylorSeries

@[expose] public section

/-! Scalar Taylor coefficients and uniform geometric remainder estimates. -/

noncomputable section

namespace Hilbert16.Transfer.Slow

open Set Filter Topology Metric ODE
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]

namespace Taylor

def term (f : ℂ → ℂ) (n : ℕ) := iteratedDeriv n f 0 / n.factorial

def expand (f : ℂ → ℂ) (n : ℕ) (z : ℂ) := ∑ k ∈ Finset.range n, term f k*z^k

structure Disc (f : ℂ → ℂ) (r M : ℝ) : Prop where
  pos : 0 < r
  hol : ∀ z, ‖z‖ ≤ r → AnalyticAt ℂ f z
  bound : ∀ z, ‖z‖ ≤ r → ‖f z‖ ≤ M

variable {f g : ℂ → ℂ} {r M : ℝ} {z : ℂ}

lemma Disc.nonneg (h : Disc f r M) : 0 ≤ M :=
  (norm_nonneg _).trans (h.bound 0 (by simpa using h.pos.le))

lemma Disc.diff (h : Disc f r M) : DiffContOnCl ℂ f (ball 0 r) :=
  ⟨fun _ hx => (h.hol _ (mem_ball_zero_iff.mp hx).le).differentiableAt.differentiableWithinAt,
   fun _ hx => (h.hol _ (mem_closedBall_zero_iff.mp (closure_ball_subset_closedBall hx))).continuousAt.continuousWithinAt⟩

theorem Disc.coefficient (h : Disc f r M) (n : ℕ) : ‖term f n‖ ≤ M/r^n := by
  have hd := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n h.pos h.diff
    (fun _ hw => h.bound _ (mem_closedBall_zero_iff.mp (sphere_subset_closedBall hw)))
  rw [term,norm_div,Complex.norm_natCast,div_le_iff₀ (by exact_mod_cast n.factorial_pos)]
  exact hd.trans_eq (by ring)

lemma Disc.sums (h : Disc f r M) (hz : ‖z‖ < r) :
    HasSum (fun k => term f k*z^k) (f z) := by
  have hs := Complex.hasSum_taylorSeries_on_ball h.diff.1 (mem_ball_zero_iff.mpr hz)
  simpa only [sub_zero,smul_eq_mul,term,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using hs

theorem Disc.truncate (h : Disc f r M) (hz : ‖z‖/r ≤ 1/2) (n : ℕ) :
    ‖f z - expand f n z‖ ≤ 2*M*(‖z‖/r)^n := by
  have hq := div_nonneg (norm_nonneg z) h.pos.le
  have ht := h.sums ((div_lt_one h.pos).mp (hz.trans_lt (by norm_num)))
  have hv := (hasSum_nat_add_iff' n).mpr ht
  have hr : HasSum (fun k : ℕ => (1/2:ℝ)^k) 2 := by
    convert hasSum_geometric_of_norm_lt_one (ξ := (1/2:ℝ)) (by norm_num) using 1
    norm_num
  refine (hv.norm_le_of_bounded (hr.mul_right (M*(‖z‖/r)^n)) ?_).trans_eq (by ring)
  intro k
  rw [norm_mul,norm_pow]
  calc
    _ ≤ (M/r^(k+n))*‖z‖^(k+n) := mul_le_mul_of_nonneg_right (h.coefficient _) (by positivity)
    _ = (‖z‖/r)^k*(M*(‖z‖/r)^n) := by rw [div_pow,div_pow,pow_add,pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq hz _) (mul_nonneg h.nonneg (pow_nonneg hq _))

lemma term_sub (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    term (f-g) n = term f n-term g n := by
  simp only [term,iteratedDeriv_sub hf.contDiffAt hg.contDiffAt,sub_div]

theorem coefficient_zero {n j : ℕ} (hn : n < j)
    (h : ∀ᶠ d in 𝓝[>] (0:ℝ), Disc f d (M*d^j)) : term f n = 0 := by
  have hu : ∀ᶠ d in 𝓝[>] (0:ℝ), ‖term f n‖ ≤ M*d^(j-n) := by
    filter_upwards [h] with d hd
    refine (hd.coefficient n).trans_eq ?_
    rw [pow_sub₀ d hd.pos.ne' hn.le]
    ring
  have ht : Tendsto (fun d : ℝ => M*d^(j-n)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hc : Continuous (fun d : ℝ => M*d^(j-n)) := by fun_prop
    simpa [zero_pow (by omega : j-n ≠ 0)] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact norm_eq_zero.mp (le_antisymm (ge_of_tendsto ht hu) (norm_nonneg _))

theorem hol {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : E × ℂ → ℂ} {p : E}
    (h : AnalyticAt ℂ F (p,0)) (j : ℕ) : AnalyticAt ℂ (fun p => term (fun z => F (p,z)) j) p := by
  have hh := ((Interior.Scalar.jet_analytic j h).comp_of_eq (x := p)
    (analyticAt_id.prod (analyticAt_const (v := (0:ℂ)))) rfl)
  exact hh.mul (analyticAt_const (v := (j.factorial:ℂ)⁻¹))

end Taylor
end Hilbert16.Transfer.Slow


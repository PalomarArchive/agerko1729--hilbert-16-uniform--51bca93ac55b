module

public import Hilbert16.Flags.JetInterpolation

@[expose] public section

/-! Entire test paths with prescribed jets about any real center. -/

noncomputable section
open Filter Set Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Gaussian
variable {m : ℕ}

def mono (k n : ℕ) (u c : ℝ) (z : ℂ) := (c:ℂ)^k * jet k n (c * (z-u))

theorem analytic_mono (k n : ℕ) (u c : ℝ) (z : ℂ) : AnalyticAt ℂ (mono k n u c) z :=
  analyticAt_const.mul ((analytic k n _).comp (analyticAt_const.mul (analyticAt_id.sub analyticAt_const)))

theorem symmetric_mono (k n : ℕ) (u c : ℝ) (z : ℂ) :
    mono k n u c (conj z) = conj (mono k n u c z) := by
  simp [mono,← symmetric]

theorem deriv_mono (k n : ℕ) (u c : ℝ) (z : ℂ) :
    HasDerivAt (mono k n u c) (mono (k+1) n u c z) z := by
  have hd := ((hasDerivAt_id z).sub_const (u:ℂ)).const_mul (c:ℂ)
  convert ((deriv k n _).comp z hd).const_mul ((c:ℂ)^k) using 1
  · rfl
  simp only [mono,pow_succ,id_eq,mul_one]
  ring

theorem return_mono (k n : ℕ) (u : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ => mono k n u c x) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => x-u) atTop atTop := tendsto_atTop_add_const_right _ (-u) tendsto_id
  simpa [mono,comp_def] using ((returns k n).comp (h.const_mul_atTop hc)).const_mul ((c:ℂ)^k)

theorem bound_mono (k n : ℕ) (D : ℝ) : ∃ M ≥ 0, ∀ u c : ℝ, ∀ z : ℂ,
    |c| * |z.im| ≤ D → ‖mono k n u c z‖ ≤ |c|^k * M := by
  obtain ⟨M,hM,hm⟩ := bounded k n D
  refine ⟨M,hM,fun u c z h => ?_⟩
  rw [mono,norm_mul,norm_pow,norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hm _ (by simpa [abs_mul] using h)) (pow_nonneg (abs_nonneg _) _)

structure Data (m : ℕ) where
  center : ℝ
  limit : ℝ
  offset : ℝ
  valueRate : ℝ
  jetRate : ℝ
  jets : Jets m

namespace Data
variable (D : Data m)

def a := coeff D.offset D.jetRate D.valueRate D.jets
def series (k : ℕ) (z : ℂ) :=
  ∑ i, (D.a i : ℂ) * mono k (i.val+1) D.center D.jetRate z
def base (k : ℕ) : ℂ := if k = 0 then D.limit else 0
def path (k : ℕ) (z : ℂ) := D.base k + D.offset * mono k 0 D.center D.valueRate z + D.series k z

theorem analytic (k : ℕ) (z : ℂ) : AnalyticAt ℂ (D.path k) z :=
  (analyticAt_const.add (analyticAt_const.mul (analytic_mono _ _ _ _ z))).add
    (Finset.analyticAt_fun_sum _ fun _ _ => analyticAt_const.mul (analytic_mono _ _ _ _ z))

theorem symmetric (k : ℕ) (z : ℂ) : D.path k (conj z) = conj (D.path k z) := by
  simp [path,base,series,symmetric_mono,apply_ite]

theorem deriv (k : ℕ) (z : ℂ) : HasDerivAt (D.path k) (D.path (k+1) z) z := by
  have hs : HasDerivAt (D.series k) (D.series (k+1) z) z :=
    HasDerivAt.fun_sum fun i _ => (deriv_mono _ _ _ _ z).const_mul (D.a i : ℂ)
  exact ((hasDerivAt_const _ (D.base k)).add ((deriv_mono _ _ _ _ z).const_mul (D.offset:ℂ))).add hs

theorem complexJet (k : ℕ) : iteratedDeriv k (D.path 0) = D.path k := by
  induction k with
  | zero => simp
  | succ k ih => rw [iteratedDeriv_succ,ih]; exact funext fun z => (D.deriv k z).deriv

theorem realJet (k : ℕ) :
    iteratedDeriv k (fun x : ℝ => (D.path 0 x).re) = fun x : ℝ => (D.path k x).re := by
  induction k with
  | zero => simp
  | succ k ih => rw [iteratedDeriv_succ,ih]; exact funext fun z => (D.deriv k z).real_of_complex.deriv

theorem anchor : D.path 0 D.center = ↑(D.limit + D.offset) := by
  simp [path,base,series,mono,jet,kernel]

theorem prescribed (h : D.jetRate ≠ 0) (i : Fin m) : D.path (i.val+1) D.center = D.jets i := by
  have he := congrArg Complex.ofReal (coeff_eq D.offset D.jetRate D.valueRate D.jets h i)
  have hr (k n) : ((jet k n 0).re : ℂ) = jet k n 0 := real k n 0
  simp only [ofReal_add,ofReal_mul,ofReal_pow,ofReal_sum,hr,Finset.mul_sum] at he
  simpa [path,base,series,a,mono,mul_assoc,mul_left_comm] using he

theorem returns (k : ℕ) (hd : 0 < D.valueRate) (hc : 0 < D.jetRate) :
    Tendsto (fun u : ℝ => D.path k u) atTop (𝓝 (D.base k)) := by
  have hs : Tendsto (fun u : ℝ => D.series k u) atTop (𝓝 0) := by
    have h (i : Fin m) := (return_mono k (i.val+1) D.center hc).const_mul (D.a i : ℂ)
    simpa [series] using tendsto_finsetSum Finset.univ fun i _ => h i
  simpa [path] using (((return_mono k 0 D.center hd).const_mul (D.offset:ℂ)).const_add (D.base k)).add hs

end Data
end Hilbert16.Flags.Gaussian

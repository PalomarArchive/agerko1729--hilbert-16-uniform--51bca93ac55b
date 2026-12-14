module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-! # Scalar jets with analytic coefficient arguments (§12.11) -/

namespace Hilbert16.Interior.Scalar

open Filter Set Function
open scoped Topology

noncomputable section

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]

def jet (f : P × ℂ → ℂ) (j : ℕ) (w : P × ℂ) := iteratedDeriv j (fun z => f (w.1,z)) w.2

theorem jet_analytic (j : ℕ) {f : P × ℂ → ℂ} {w : P × ℂ} (h : AnalyticAt ℂ f w) :
    AnalyticAt ℂ (jet f j) w := by
  induction j generalizing w with
  | zero =>
    have he : jet f 0 = f := by funext w; simp [jet]
    rwa [he]
  | succ j ih =>
    let H := fun z => fderiv ℂ (jet f j) z (0,1)
    have ha : AnalyticAt ℂ H w :=
      ((ContinuousLinearMap.apply ℂ ℂ ((0,1):P × ℂ)).analyticAt _).comp (ih h).fderiv
    apply ha.congr
    filter_upwards [h.eventually_analyticAt] with q hq
    have hd := (ih hq).differentiableAt.hasFDerivAt.comp_hasDerivAt q.2
      ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' _))
    unfold jet
    rw [iteratedDeriv_succ]
    exact hd.deriv.symm

def size (m : ℕ) (f : P × ℂ → ℂ) (w : P × ℂ) := ∑ j ∈ Finset.range (m+1), ‖jet f j w‖

omit [NormedAddCommGroup P] [NormedSpace ℂ P] in
theorem size_pos {m j : ℕ} {f : P × ℂ → ℂ} {w : P × ℂ} (hj : j ≤ m) (hn : jet f j w ≠ 0) :
    0 < size m f w :=
  Finset.sum_pos' (fun _ _ => norm_nonneg _) ⟨j,Finset.mem_range.mpr (Nat.lt_succ_of_le hj),norm_pos_iff.mpr hn⟩

theorem size_continuous {m : ℕ} {f : P × ℂ → ℂ} {K : Set (P × ℂ)}
    (ha : AnalyticOnNhd ℂ f K) : ContinuousOn (size m f) K :=
  continuousOn_finsetSum _ fun j _ w hw => (jet_analytic j (ha w hw)).continuousAt.norm.continuousWithinAt

abbrev Coeff (m : ℕ) := Fin (m+1) → ℂ

variable {m : ℕ}

def poly (a : Coeff m) (z : ℂ) := ∑ i, a i*z^i.val

theorem analytic_poly (w : Coeff m × ℂ) : AnalyticAt ℂ (fun q => poly q.1 q.2) w := by
  unfold poly
  exact Finset.analyticAt_fun_sum _ fun i _ =>
    (analyticAt_pi_iff.mp analyticAt_fst i).mul (analyticAt_snd.fun_pow _)

theorem at_poly (a : Coeff m) (z : ℂ) : AnalyticAt ℂ (poly a) z :=
  (analytic_poly (a,z)).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl

theorem poly_deriv (a : Coeff m) (k : ℕ) (z : ℂ) :
    iteratedDeriv k (poly a) z = ∑ i, a i*((i.val.descFactorial k:ℂ)*z^(i.val-k)) := by
  have ha (i : Fin (m+1)) : ContDiffAt ℂ k (fun z : ℂ => a i*z^i.val) z :=
    contDiffAt_const.mul (contDiffAt_id.pow _)
  unfold poly
  rw [iteratedDeriv_fun_sum (fun i _ => ha i)]
  simp [iteratedDeriv_const_mul_field]

theorem leading (a : Coeff m) (i : Fin (m+1)) (z : ℂ)
    (h : ∀ j, i < j → a j = 0) : iteratedDeriv i.val (poly a) z = a i*i.val.factorial := by
  rw [poly_deriv,Finset.sum_eq_single i]
  · simp [Nat.descFactorial_self]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with hlt|hgt
    · simp [Nat.descFactorial_of_lt (show j.val < i.val from hlt)]
    simp [h j hgt]
  simp

theorem high {a : Coeff m} (h : a ≠ 0) (z : ℂ) : ∃ j ≤ m, iteratedDeriv j (poly a) z ≠ 0 := by
  have he : ∃ j, a j ≠ 0 := by
    by_contra! h'
    exact h (funext h')
  let s := Finset.univ.filter (fun j => a j ≠ 0)
  have hs : s.Nonempty := by simpa [s,Finset.nonempty_def] using he
  let j := s.max' hs
  have hj := (Finset.mem_filter.mp (s.max'_mem hs)).2
  have hg (i) (hi : j < i) : a i = 0 := by
    by_contra hn
    exact hi.not_ge (s.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))
  refine ⟨j.val,Nat.le_of_lt_succ j.isLt,?_⟩
  rw [leading a j z hg]
  exact mul_ne_zero hj (by exact_mod_cast Nat.factorial_ne_zero j.val)

end
end Hilbert16.Interior.Scalar

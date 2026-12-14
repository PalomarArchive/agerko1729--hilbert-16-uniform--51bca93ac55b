module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

@[expose] public section

/-!
# Bounded coefficient sequences

We use a Banach space of bounded coefficients after rescaling the
last variable. Multiplication by a power of that variable is a linear
shift. Evaluation near zero is given by the resolvent of the opposite
shift, followed by taking the constant coefficient.
-/

open Filter BoundedContinuousFunction
open scoped Topology BoundedContinuousFunction

noncomputable section

namespace Hilbert16.Weierstrass

abbrev B := ℕ →ᵇ ℝ

def drop (n : ℕ) : B →L[ℝ] B :=
  compContinuousCLM ℝ ℝ ⟨fun k => k+n, continuous_of_discreteTopology⟩

def shift (n : ℕ) : B →L[ℝ] B := by
  let s (x : B) : B := ofNormedAddCommGroupDiscrete
    (fun k => if n ≤ k then x (k-n) else 0) ‖x‖ (by
      intro k; split_ifs
      · exact x.norm_coe_le_norm _
      · simp)
  let d : B →ₗ[ℝ] B :=
    { toFun := s
      map_add' := by
        intro x y; ext k
        by_cases h : n ≤ k <;> simp [s, h]
      map_smul' := by
        intro c x; ext k
        by_cases h : n ≤ k <;> simp [s, h] }
  refine d.mkContinuous 1 fun x => ?_
  rw [one_mul, norm_le (norm_nonneg _)]
  intro k
  change ‖if n ≤ k then x (k-n) else 0‖ ≤ ‖x‖
  split_ifs
  · exact x.norm_coe_le_norm _
  · simp

@[simp] theorem drop_apply (n : ℕ) (x : B) (k : ℕ) : drop n x k = x (k+n) := rfl

@[simp] theorem shift_apply (n : ℕ) (x : B) (k : ℕ) :
    shift n x k = if n ≤ k then x (k-n) else 0 := rfl

@[simp] theorem shift_zero (x : B) : shift 0 x = x := by ext; simp

@[simp] theorem drop_shift (n : ℕ) (x : B) : drop n (shift n x) = x := by ext; simp

theorem shift_drop (n : ℕ) (x : B) (h : ∀ i < n, x i = 0) : shift n (drop n x) = x := by
  ext i
  by_cases hn : n ≤ i
  · simp [hn, Nat.sub_add_cancel hn]
  · simp [hn, h i (Nat.lt_of_not_ge hn)]

theorem drop_one_shift_succ (n : ℕ) (x : B) : drop 1 (shift (n+1) x) = shift n x := by
  ext k
  simp

def basisVector (n : ℕ) : B :=
  ofNormedAddCommGroupDiscrete (fun k => if k = n then 1 else 0) 1 (by intro k; split_ifs <;> simp)

@[simp] theorem basisVector_apply (n k : ℕ) : basisVector n k = if k = n then 1 else 0 := rfl

theorem norm_basisVector (n : ℕ) : ‖basisVector n‖ ≤ 1 := by
  rw [norm_le zero_le_one]
  intro k
  simp only [basisVector_apply]; split_ifs <;> simp

theorem shift_basisVector_zero (n : ℕ) : shift n (basisVector 0) = basisVector n := by
  ext k
  simp only [shift_apply, basisVector_apply]
  split_ifs <;> first | rfl | omega

def ev (t : ℝ) : B →L[ℝ] ℝ :=
  (evalCLM ℝ 0).comp (Ring.inverse (1 - t • drop 1))

private theorem one_sub_zero : 1 - (0 : ℝ) • drop 1 = 1 := by
  ext b k
  simp

@[simp] theorem ev_zero (b : B) : ev 0 b = b 0 := by
  rw [ev, one_sub_zero, Ring.inverse_one]
  rfl

private theorem analyticAt_resolvent {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (A : X →L[ℝ] X) (b : X) :
    AnalyticAt ℝ (fun p : ℝ × X => Ring.inverse (1 - p.1 • A) p.2) (0,b) := by
  let R := X →L[ℝ] X
  have hs : AnalyticAt ℝ (fun p : ℝ × X => p.1 • A) (0,b) := analyticAt_fst.smul analyticAt_const
  have hi : AnalyticAt ℝ (fun p : ℝ × X => Ring.inverse (1 - p.1 • A)) (0,b) :=
    (analyticAt_inverse_one_sub ℝ R).comp_of_eq hs (by simp)
  exact ((ContinuousLinearMap.id ℝ R).analyticAt_bilinear _).comp₂ hi analyticAt_snd

theorem analyticAt_ev (b : B) :
    AnalyticAt ℝ (fun p : ℝ × B => ev p.1 p.2) (0,b) :=
  ((evalCLM ℝ 0 : B →L[ℝ] ℝ).analyticAt _).comp (analyticAt_resolvent (drop 1) b)

private theorem eventually_isUnit {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (A : X →L[ℝ] X) : ∀ᶠ t in 𝓝 (0 : ℝ), IsUnit (1 - t • A) := by
  have hc : ContinuousAt (fun t : ℝ => 1 - t • A) 0 := by fun_prop
  have hu : IsUnit (1 - (0 : ℝ) • A) := by simp
  exact hc.eventually (Units.isOpen.mem_nhds hu)

theorem eventually_ev :
    ∀ᶠ t in 𝓝 (0 : ℝ), (∀ n b, ev t (shift n b) = t ^ n * ev t b) ∧
      ∀ n, ev t (basisVector n) = t ^ n := by
  filter_upwards [eventually_isUnit (drop 1)] with t ht
  have h : ∀ b : B, ev t b - t * ev t (drop 1 b) = b 0 := by
    intro b
    have he := DFunLike.congr_fun (Ring.inverse_mul_cancel _ ht) b
    change Ring.inverse (1 - t • drop 1) (b - t • drop 1 b) = b at he
    have he' : ev t (b - t • drop 1 b) = b 0 := congrArg (fun x : B => x 0) he
    simpa using he'
  have hs : ∀ n b, ev t (shift n b) = t ^ n * ev t b := by
    intro n b
    induction n with
    | zero => simp
    | succ n ih =>
      have he := h (shift (n+1) b)
      rw [drop_one_shift_succ, ih, shift_apply, ite_eq_right (by omega), sub_eq_zero] at he
      rw [he, pow_succ', mul_assoc]
  refine ⟨hs, fun n => ?_⟩
  have h0 : ev t (basisVector 0) = 1 := by
    have hd : drop 1 (basisVector 0) = 0 := by ext; simp
    simpa [hd] using h (basisVector 0)
  rw [← shift_basisVector_zero n, hs, h0, mul_one]

end Hilbert16.Weierstrass

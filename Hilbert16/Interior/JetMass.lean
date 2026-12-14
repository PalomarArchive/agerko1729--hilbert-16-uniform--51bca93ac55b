module

public import Hilbert16.Interior.Depressed
public import Mathlib.Analysis.Complex.Liouville

@[expose] public section

/-! # Perturbation and Cauchy estimates for finite jets (§12.14) -/

noncomputable section
open Set Metric
namespace Hilbert16.Interior.Scalar

def mass (m : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℝ := ∑ j ∈ Finset.range (m+1), ‖iteratedDeriv j f z‖

variable {m : ℕ} {f g : ℂ → ℂ} {z : ℂ}

theorem entry {n : ℕ} (h : n ≤ m) : ‖iteratedDeriv n f z‖ ≤ mass m f z :=
  Finset.single_le_sum (fun j _ => norm_nonneg (iteratedDeriv j f z)) (Finset.mem_range.mpr (Nat.lt_succ_of_le h))

theorem mass_mono {n : ℕ} (h : n ≤ m) : mass n f z ≤ mass m f z :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => norm_nonneg _)

theorem mass_add (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) :
    mass m (f+g) z ≤ mass m f z + mass m g z := by
  unfold mass
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [iteratedDeriv_add hf.contDiffAt hg.contDiffAt]
  exact norm_add_le ..

theorem mass_sub (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) :
    mass m (f-g) z ≤ mass m f z + mass m g z := by
  unfold mass
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [iteratedDeriv_sub hf.contDiffAt hg.contDiffAt]
  exact norm_sub_le ..

theorem mass_mul (v : ℂ) (f : ℂ → ℂ) (m : ℕ) (z : ℂ) :
    mass m (fun t => v*f t) z = ‖v‖ * mass m f z := by
  simp only [mass,iteratedDeriv_const_mul_field,norm_mul,Finset.mul_sum]

theorem mass_id (m : ℕ) (z : ℂ) : mass (m+1) id z = ‖z‖+1 := by
  induction m with
  | zero => simp [mass,Finset.sum_range_succ]
  | succ m ih =>
    unfold mass
    rw [Finset.sum_range_succ]
    change mass (m+1) id z + _ = _
    rw [ih,iteratedDeriv_id]
    simp

def cauchy (m : ℕ) (r : ℝ) := ∑ j ∈ Finset.range (m+1), (j.factorial:ℝ)/r^j

theorem cauchy_pos (m : ℕ) {r : ℝ} (hr : 0 < r) : 0 < cauchy m r :=
  Finset.sum_pos (by intros; positivity) ⟨0,by simp⟩

theorem mass_cauchy {r M : ℝ} (hr : 0 < r) (hf : AnalyticOnNhd ℂ f (closedBall z r))
    (h : ∀ y ∈ sphere z r, ‖f y‖ ≤ M) : mass m f z ≤ cauchy m r * M := by
  have hs : DiffContOnCl ℂ f (ball z r) :=
    ⟨hf.differentiableOn.mono ball_subset_closedBall,hf.continuousOn.mono closure_ball_subset_closedBall⟩
  unfold mass cauchy
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [div_mul_eq_mul_div]
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr hs h

theorem small_mass (m : ℕ) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    ∃ ε > 0, ∀ (f : ℂ → ℂ) (z : ℂ), AnalyticOnNhd ℂ f (closedBall z r) →
      (∀ y ∈ sphere z r, ‖f y‖ ≤ ε) → mass m f z ≤ δ := by
  have hc := cauchy_pos m hr
  refine ⟨δ/cauchy m r,div_pos hδ hc,fun f z hf h => ?_⟩
  simpa only [mul_div_cancel₀ _ hc.ne'] using mass_cauchy (m := m) hr hf h

end Hilbert16.Interior.Scalar

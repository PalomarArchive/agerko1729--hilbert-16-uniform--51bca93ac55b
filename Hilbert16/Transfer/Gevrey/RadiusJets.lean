module

public import Hilbert16.Transfer.Gevrey.ExpJets

@[expose] public section

/-! Real derivatives of the gate radius. The Cauchy estimate only
uses changes in the complex logarithm, so its imaginary part need
not be bounded. -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Transfer.Gevrey
open AnalyticSeries
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  {F : E → ℂ} {z : E} {D X r : ℝ} {k N : ℕ}

theorem radius_jets (N : ℕ) (D : ℝ) : ∃ M,∀ {F : E → ℂ} {z : E} {X r : ℝ},
    AnalyticAt ℂ F z → 1 ≤ X → Real.exp (-X) ≤ r → (F z).re ≤ D*X →
    Bound (fun w => F w - F z) z r 1 →
    ContDiffAt ℝ N (fun w => Real.exp (F w).re) z ∧
      ∀ k ≤ N,‖iteratedFDeriv ℝ k (fun w => Real.exp (F w).re) z‖ ≤ Real.exp (M*X) := by
  let H := (N:ℝ)*(N+1+1)
  have hH : 0 ≤ H := by unfold H; positivity
  refine ⟨|(N.factorial:ℝ)|+D+N*H,?_⟩
  intro F z X r ha hX hr he hb
  have hu := zero_le_one.trans hX
  have hF : ContDiffAt ℝ N F z := ha.restrictScalars.contDiffAt
  have hR := Complex.reCLM.contDiff.contDiffAt.comp z hF
  refine ⟨hR.exp,fun k hk => ?_⟩
  have hA : 1 ≤ Real.exp (H*X) := Real.one_le_exp (mul_nonneg hH hu)
  have hC : ‖Complex.reCLM‖ ≤ 1 := Complex.reCLM.opNorm_le_bound zero_le_one (by
    intro x; change |x.re| ≤ 1*‖x‖; rw [one_mul]; exact Complex.abs_re_le_norm x)
  have hh := jet_comp (g := Real.exp) (A := Real.exp (H*X)) (B := Real.exp (D*X)) hR
    Real.contDiff_exp.contDiffAt hk (fun i hi hi' => ?_) (fun i _ => ?_)
  · refine hh.trans ?_
    rw [add_mul,add_mul _ _ X,Real.exp_add,Real.exp_add,show Real.exp ((N:ℝ)*H*X) = Real.exp (H*X)^N by rw [mul_assoc,Real.exp_nat_mul]]
    exact mul_le_mul (mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr (Nat.factorial_le hk)).trans (constant_exp _ hX)) (Real.exp_pos _).le)
      (pow_le_pow_right₀ hA hk) (by positivity) (by positivity)
  · have hi' := hi'.trans hk
    have hb := hb.exp_jet (D := 1) zero_le_one hX (by rwa [one_mul]) hi'
    rw [jet_sub_const hF hi' (by omega),mul_one] at hb
    exact (Complex.reCLM.norm_iteratedFDeriv_comp_left hF (by exact_mod_cast hi')).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hC).trans (hb.trans (by simpa only [pow_one] using pow_le_pow_right₀ hA hi)))
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_eq_iterate,Real.iter_deriv_exp,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr he

end Hilbert16.Transfer.Gevrey

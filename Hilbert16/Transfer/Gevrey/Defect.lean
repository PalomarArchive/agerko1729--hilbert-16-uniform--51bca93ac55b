module

public import Hilbert16.Transfer.Gevrey.Bounds
public import Hilbert16.Gluing.Interpolation

@[expose] public section

/-! The antiholomorphic derivative of a smooth truncation.
Only the terms currently being turned on contribute to it. -/

noncomputable section

namespace Hilbert16.Transfer.Gevrey

open Set Filter Topology
open Real (smoothTransition)

open Complex CauchyGreen Gluing

variable {V : ℂ → ℝ} {A : ℕ → ℂ → ℂ} {z : ℂ} {C h : ℝ} {j m n : ℕ}

private lemma derivative_bound : ∃ K ≥ (0:ℝ), ∀ t, |deriv smoothTransition t| ≤ K := by
  have hc := ((smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).abs
  obtain ⟨K,hK⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image hc.continuousOn
  refine ⟨max 0 K,le_max_left _ _,fun t => ?_⟩
  by_cases ht : t ∈ Icc (0:ℝ) 1
  · exact (hK (mem_image_of_mem _ ht)).trans (le_max_right _ _)
  have hh : ∃ c, smoothTransition =ᶠ[𝓝 t] fun _ => c := by
    rcases not_and_or.mp ht with h | h
    · exact ⟨0,(eventually_lt_nhds (lt_of_not_ge h)).mono fun _ hu => smoothTransition.zero_of_nonpos hu.le⟩
    exact ⟨1,(eventually_gt_nhds (lt_of_not_ge h)).mono fun _ hu => smoothTransition.one_of_one_le hu.le⟩
  obtain ⟨c,hc⟩ := hh
  rw [hc.deriv_eq,deriv_const,abs_zero]
  exact le_max_left _ _

lemma dbar_gate (hv : DifferentiableAt ℝ V z) (j : ℕ) :
    dbar (fun x => gate (V x) j) z =
      ((deriv smoothTransition (V z-j):ℝ):ℂ) * dbar (fun x => (V x:ℂ)) z := by
  have hr := ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero (V z-j)).hasDerivAt
  have ha := (ofRealCLM.hasFDerivAt.comp z (hr.comp_hasFDerivAt z (hv.hasFDerivAt.sub_const (j:ℝ)))).fderiv
  have hb := (ofRealCLM.hasFDerivAt.comp z hv.hasFDerivAt).fderiv
  change fderiv ℝ (fun x => gate (V x) j) z = _ at ha
  change fderiv ℝ (fun x => (V x:ℂ)) z = _ at hb
  unfold dbar
  rw [ha,hb]
  let d := deriv smoothTransition (V z-j)
  change ((d*fderiv ℝ V z 1:ℝ) + I*(d*fderiv ℝ V z I:ℝ))/2 =
    (d:ℂ)*(((fderiv ℝ V z 1:ℝ) + I*(fderiv ℝ V z I:ℝ))/2)
  push_cast
  ring

lemma dbar_gate_inactive (hv : ContinuousAt V z) (hj : (j:ℝ)+1 < V z) :
    dbar (fun x => gate (V x) j) z = 0 := by
  have he : (fun x => gate (V x) j) =ᶠ[𝓝 z] fun _ => 1 :=
    (hv.eventually (eventually_gt_nhds hj)).mono fun _ h => gate_one h.le
  exact (dbar_congr he).trans (dbar_eq_zero (differentiableAt_const _))

lemma dbar_sum (hd : ∀ j < n, DifferentiableAt ℝ (A j) z) :
    dbar (fun x => sum (fun j => A j x) n) z = sum (fun j => dbar (A j) z) n := by
  induction n with
  | zero => exact dbar_eq_zero (differentiableAt_const _)
  | succ n ih =>
    have ht (j : ℕ) (hj : j < n) := hd j (Nat.lt_succ_of_lt hj)
    have h₁ : DifferentiableAt ℝ (fun x => sum (fun j => A j x) n) z :=
      DifferentiableAt.fun_sum fun _ hj => ht _ (Finset.mem_range.mp hj)
    simp only [sum_succ]
    rw [dbar_add h₁ (hd _ (Nat.lt_succ_self n)),ih ht]

lemma dbar_formula (hv : ContDiffAt ℝ 1 V z) (hn : V z < n) (ha : ∀ j < n, AnalyticAt ℂ (A j) z) :
    dbar (realize V A) z = sum (fun j => dbar (fun x => gate (V x) j) z * A j z) n := by
  have hd (j) := (gate_smooth hv j).differentiableAt one_ne_zero
  have he (j) (hj : j < n) := (ha j hj).differentiableAt
  have ht := dbar_sum (A := fun j x => gate (V x) j * A j x)
    (fun j hj => (hd j).mul ((he j hj).restrictScalars ℝ))
  rw [dbar_congr (realize_eq hv.continuousAt hn)]
  refine ht.trans (sum_congr fun j hj => ?_)
  rw [dbar_mul (hd j) ((he j hj).restrictScalars ℝ),dbar_eq_zero (he j hj),mul_zero,zero_add,mul_comm]

/-- The constant is independent of the coefficients, the phase,
and the truncation parameter. -/
theorem defect_bound : ∃ K ≥ (0:ℝ), ∀ {V : ℂ → ℝ} {A : ℕ → ℂ → ℂ} {z : ℂ} {C h : ℝ} {m n : ℕ},
    ContDiffAt ℝ 1 V z → (m:ℝ) < V z → V z < n → 0 ≤ C → 0 ≤ h → h*n ≤ 1/2 →
    (∀ j < n, AnalyticAt ℂ (A j) z) → (∀ j, m ≤ j → j < n → ‖A j z‖ ≤ major C h j) →
    ‖dbar (realize V A) z‖ ≤ K*C*‖dbar (fun x => (V x:ℂ)) z‖ * Real.exp (-(m:ℝ)/2) := by
  obtain ⟨K,hK,hder⟩ := derivative_bound
  refine ⟨2*K,by positivity,?_⟩
  intro V A z C h m n hv hm hn hC hh ht ha hb
  let g := fun j => dbar (fun x => gate (V x) j) z * A j z
  let M := K*C*‖dbar (fun x => (V x:ℂ)) z‖
  have hM : 0 ≤ M := by unfold M; positivity
  have hmn : m ≤ n := Nat.cast_le.mp (hm.trans hn).le
  have h₀ : sum g m = 0 := by
    unfold sum
    refine Finset.sum_eq_zero fun j hj => ?_
    have hu : (j:ℝ)+1 ≤ m := by exact_mod_cast Finset.mem_range.mp hj
    rw [show g j = _ * A j z from rfl,dbar_gate_inactive hv.continuousAt (hu.trans_lt hm),zero_mul]
  have h₁ (j : ℕ) (hj : m ≤ j) (hj' : j < n) : ‖g j‖ ≤ major M h j := by
    unfold g
    rw [dbar_gate (hv.differentiableAt one_ne_zero),norm_mul,norm_mul,norm_real,Real.norm_eq_abs]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right (hder _) (norm_nonneg _))
      (hb _ hj hj') (norm_nonneg _) (by positivity)).trans_eq ?_
    unfold major M
    ring
  have h₂ := tail hM hh hmn ht h₁
  rw [h₀,sub_zero] at h₂
  rw [dbar_formula hv hn ha]
  refine h₂.trans ((mul_le_mul_of_nonneg_left (geometric hM hh ht hmn) two_pos.le).trans_eq ?_)
  unfold M
  ring

end Hilbert16.Transfer.Gevrey


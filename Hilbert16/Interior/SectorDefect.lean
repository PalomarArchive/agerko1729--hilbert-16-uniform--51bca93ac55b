module

public import Hilbert16.Interior.SectorFund

@[expose] public section

/-! # The moving cutoff has exponentially small Wirtinger defect -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Transfer.Sector
open Gevrey CauchyGreen Gluing
open Real (smoothTransition)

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


theorem geom_defect : ∃ K ≥ (0:ℝ), ∀ {V : ℂ → ℝ} {A : ℕ → ℂ → ℂ} {z : ℂ} {C : ℝ} {m n : ℕ},
    ContDiffAt ℝ 1 V z → (m:ℝ) < V z → V z < n → 0 ≤ C →
    (∀ j < n, AnalyticAt ℂ (A j) z) → (∀ j, m ≤ j → j < n → ‖A j z‖ ≤ C*decay j) →
    ‖dbar (realize V A) z‖ ≤ K*C*‖dbar (fun x => (V x:ℂ)) z‖ * Real.exp (-(m:ℝ)/2) := by
  obtain ⟨K,hK,hder⟩ := derivative_bound
  refine ⟨2*K,by positivity,?_⟩
  intro V A z C m n hv hm hn hC ha hb
  let g := fun j => dbar (fun x => gate (V x) j) z * A j z
  let M := K*C*‖dbar (fun x => (V x:ℂ)) z‖
  have hM : 0 ≤ M := by unfold M; positivity
  have hmn : m ≤ n := Nat.cast_le.mp (hm.trans hn).le
  have h₀ : sum g m = 0 := by
    unfold sum
    refine Finset.sum_eq_zero fun j hj => ?_
    have hu : (j:ℝ)+1 ≤ m := by exact_mod_cast Finset.mem_range.mp hj
    rw [show g j = _ * A j z from rfl,dbar_gate_inactive hv.continuousAt (hu.trans_lt hm),zero_mul]
  have h₁ (j : ℕ) (hj : m ≤ j) (hj' : j < n) : ‖g j‖ ≤ M*decay j := by
    unfold g
    rw [dbar_gate (hv.differentiableAt one_ne_zero),norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right (hder _) (norm_nonneg _))
      (hb _ hj hj') (norm_nonneg _) (by positivity)).trans_eq ?_
    unfold M
    ring
  have h₂ := geom_tail hmn hM h₁
  rw [h₀,sub_zero] at h₂
  rw [dbar_formula hv hn ha]
  refine h₂.trans ((mul_le_mul_of_nonneg_left (decay_exp m) (by positivity)).trans_eq ?_)
  unfold M
  ring

theorem geom_shift : ∃ K ≥ (0:ℝ), ∀ {H : ℂ → ℂ} {A : ℕ → ℂ → ℂ} {z : ℂ} {C ρ a : ℝ},
    AnalyticAt ℂ H z → 0 < ρ → 0 ≤ a → 4*(a+2) ≤ radius ρ H z → 0 ≤ C →
    (∀ j : ℕ, (j:ℝ) ≤ radius ρ H z → AnalyticAt ℂ (A j) z ∧ ‖A j z‖ ≤ C*decay j) →
    ‖dbar (realize (fun w => radius ρ H w - a) A) z‖ ≤
      K*C*radius ρ H z*‖deriv H z‖*Real.exp (-(ρ/8)*Real.exp (H z).re) := by
  obtain ⟨K,hK,h⟩ := geom_defect
  refine ⟨K,hK,?_⟩
  intro H A z C ρ a hH hr ha hd hC hA
  let X := Real.exp (H z).re
  let u := ρ*X
  have hu : 4*(a+2) ≤ u := hd
  have D : Order 0 ρ X := ⟨hr,le_rfl,by norm_num,by linarith⟩
  have hl : (lower ρ X:ℝ) < radius ρ H z-a := by
    change (⌊u/2⌋₊:ℝ) < u-a
    linarith [Nat.floor_le (by linarith : 0 ≤ u/2)]
  have hh : radius ρ H z-a < (upper ρ X:ℝ) := (sub_le_self _ ha).trans_lt D.right
  have he (j) (hj : j < upper ρ X) : (j:ℝ) ≤ radius ρ H z :=
    (Nat.cast_le.mpr (Nat.le_of_lt_succ hj)).trans (Nat.floor_le D.cutoff)
  have hD := radius_smooth hH ρ (N:=1)
  have hz : dbar (fun w => (↑(radius ρ H w-a):ℂ)) z = dbar (fun w => (↑(radius ρ H w):ℂ)) z := by
    have hf : DifferentiableAt ℝ (fun w => (↑(radius ρ H w):ℂ)) z :=
      Complex.ofRealCLM.differentiableAt.comp z (hD.differentiableAt one_ne_zero)
    simp only [Complex.ofReal_sub]
    simp only [sub_eq_add_neg]
    rw [dbar_add hf (differentiableAt_const _),dbar_eq_zero (differentiableAt_const (-↑a:ℂ)),add_zero]
  refine (h (hD.sub contDiffAt_const) hl hh hC (fun j hj => (hA j (he j hj)).1)
    (fun j _ hj => (hA j (he j hj)).2)).trans ?_
  rw [hz,mul_assoc (K*C) (radius ρ H z)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (radius_bound hr.le hH) (mul_nonneg hK hC))
    D.exp (Real.exp_pos _).le (by have : 0 ≤ radius ρ H z := D.cutoff; positivity)

end Hilbert16.Transfer.Sector

module

public import Hilbert16.Dbar
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section

/-! Mixed real derivatives from vertical derivatives and Wirtinger defects
(§5.25, Step 1). -/

noncomputable section

namespace Hilbert16.CauchyGreen

open Set Complex Filter Topology

def direction (v : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ := fderiv ℝ f z v

variable {f : ℂ → ℂ} {z : ℂ} {n : ℕ}

lemma direction_contDiffAt (h : ContDiffAt ℝ (n + 1) f z) (v : ℂ) :
    ContDiffAt ℝ n (direction v f) z :=
  (h.fderiv_right le_rfl).clm_apply contDiffAt_const

lemma dbar_contDiffAt (h : ContDiffAt ℝ (n + 1) f z) : ContDiffAt ℝ n (dbar f) z := by
  have hd : ContDiffAt ℝ n (fderiv ℝ f) z := h.fderiv_right le_rfl
  unfold dbar
  simp only [div_eq_mul_inv]
  fun_prop

lemma direction_apply (h : ContDiffAt ℝ (n + 1) f z) (v : Fin n → ℂ) (a : ℂ) :
    iteratedFDeriv ℝ n (direction a f) z v = iteratedFDeriv ℝ n (fderiv ℝ f) z v a := by
  let L := ContinuousLinearMap.apply ℝ ℂ a
  change iteratedFDeriv ℝ n (L ∘ fderiv ℝ f) z v = _
  rw [L.iteratedFDeriv_comp_left (h.fderiv_right le_rfl) le_rfl]
  rfl

lemma direction_eq (f : ℂ → ℂ) (a : ℂ) :
    direction a f = (-I * a) • direction I f + (2 * (a.re : ℂ)) • dbar f := by
  funext z
  have h : a = a.re • (1 : ℂ) + a.im • I := by simp
  change fderiv ℝ f z a = (-I * a) * fderiv ℝ f z I + (2 * (a.re : ℂ)) * dbar f z
  nth_rw 1 [h]
  rw [map_add, map_smul, map_smul, real_smul, real_smul, dbar]
  have he : -I * a = (a.im : ℂ) - (a.re : ℂ) * I := by
    nth_rw 1 [h]
    rw [real_smul, real_smul]
    linear_combination -(a.im : ℂ) * I_mul_I
  rw [he]
  ring

lemma dbar_direction (h : ContDiffAt ℝ 2 f z) (v : ℂ) :
    dbar (direction v f) z = direction v (dbar f) z := by
  have hs := h.isSymmSndFDerivAt (by simp)
  have hf : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let L := fun t : ℂ => ContinuousLinearMap.apply ℝ ℂ t
  let A := (2 : ℂ)⁻¹ • (L 1 + I • L I)
  have ha : dbar f = A ∘ fderiv ℝ f := by
    ext t
    simp [dbar, A, L, div_eq_mul_inv, mul_comm, mul_add]
  have hd : direction v f = L v ∘ fderiv ℝ f := rfl
  rw [hd, ha, dbar, direction, ((L v).hasFDerivAt.comp z hf.hasFDerivAt).fderiv,
    (A.hasFDerivAt.comp z hf.hasFDerivAt).fderiv]
  change (fderiv ℝ (fderiv ℝ f) z 1 v + I * fderiv ℝ (fderiv ℝ f) z I v) / 2 =
    (2 : ℂ)⁻¹ * (fderiv ℝ (fderiv ℝ f) z v 1 + I * fderiv ℝ (fderiv ℝ f) z v I)
  rw [hs 1 v, hs I v, div_eq_mul_inv, mul_comm]

lemma reduce_mixed (h : ContDiffAt ℝ (n + 1) f z) :
    ‖iteratedFDeriv ℝ (n + 1) f z‖ ≤
      ‖iteratedFDeriv ℝ n (direction I f) z‖ + 2 * ‖iteratedFDeriv ℝ n (dbar f) z‖ := by
  have h₁ := direction_contDiffAt h I
  have h₂ := dbar_contDiffAt h
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  let a := v (Fin.last n)
  let u := Fin.init v
  have hs₁ : ContDiffAt ℝ n ((-I * a) • direction I f) z := h₁.const_smul (-I * a)
  have hs₂ : ContDiffAt ℝ n ((2 * (a.re : ℂ)) • dbar f) z := h₂.const_smul (2 * (a.re : ℂ))
  rw [iteratedFDeriv_succ_apply_right, ← direction_apply h, direction_eq f a,
    iteratedFDeriv_add_apply hs₁ hs₂,
    iteratedFDeriv_const_smul_apply h₁, iteratedFDeriv_const_smul_apply h₂,
    add_apply, smul_apply, smul_apply, Fin.prod_univ_castSucc]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul, norm_mul, norm_neg, norm_I, one_mul, norm_real, Real.norm_eq_abs]
  have h₃ := (iteratedFDeriv ℝ n (direction I f) z).le_opNorm u
  have h₄ := (iteratedFDeriv ℝ n (dbar f) z).le_opNorm u
  calc
    _ ≤ ‖a‖ * (‖iteratedFDeriv ℝ n (direction I f) z‖ * ∏ i, ‖u i‖) +
        2 * ‖a‖ * (‖iteratedFDeriv ℝ n (dbar f) z‖ * ∏ i, ‖u i‖) := by
      gcongr
      · norm_num
      · exact abs_re_le_norm _
    _ = _ := by unfold a u Fin.init; ring

/-- Operator norm bound using only the pure vertical derivative and the lower
order derivatives of the defect. -/
theorem mixed_bound (h : ContDiffAt ℝ (n + 1) f z) :
    ‖iteratedFDeriv ℝ (n + 1) f z‖ ≤
      ‖iteratedFDeriv ℝ (n + 1) f z (fun _ => I)‖ +
      2 * ((n : ℝ) + 1) * ‖iteratedFDeriv ℝ n (dbar f) z‖ := by
  induction n generalizing f with
  | zero => simpa [direction] using reduce_mixed h
  | succ n ih =>
    have hdir : ContDiffAt ℝ (n + 1) (direction I f) z := by
      simpa only [Nat.cast_succ] using direction_contDiffAt h I
    have hD : ContDiffAt ℝ (n + 1) (dbar f) z := by
      simpa only [Nat.cast_succ] using dbar_contDiffAt h
    have h₂ : ContDiffAt ℝ 2 f z := h.of_le (by exact_mod_cast (show 2 ≤ n + 1 + 1 by omega))
    have he : dbar (direction I f) =ᶠ[𝓝 z] direction I (dbar f) := by
      filter_upwards [h₂.eventually (by simp)] with w hw using dbar_direction hw I
    have hs := ih hdir
    rw [(he.iteratedFDeriv ℝ n).eq_of_nhds] at hs
    have hd : ‖iteratedFDeriv ℝ n (direction I (dbar f)) z‖ ≤ ‖iteratedFDeriv ℝ (n + 1) (dbar f) z‖ := by
      unfold direction
      simpa only [norm_I, one_mul, norm_iteratedFDeriv_fderiv] using
        norm_iteratedFDeriv_clm_apply_const (c := I) (n := n) (hD.fderiv_right le_rfl) le_rfl
    have hv : iteratedFDeriv ℝ (n + 1) (direction I f) z (fun _ => I) =
        iteratedFDeriv ℝ (n + 1 + 1) f z (fun _ => I) := by
      rw [direction_apply h, iteratedFDeriv_succ_apply_right (f := f)]
      rfl
    rw [hv] at hs
    have hb := mul_le_mul_of_nonneg_left hd (show 0 ≤ 2 * ((n : ℝ) + 1) by positivity)
    rw [Nat.cast_succ]
    linarith [reduce_mixed h]

end Hilbert16.CauchyGreen

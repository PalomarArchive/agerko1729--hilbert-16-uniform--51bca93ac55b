module

public import Hilbert16.CauchyGreen.Derivatives

@[expose] public section

/-! Cauchy transforms commute with ordered partial derivatives. -/

noncomputable section

namespace Hilbert16.CauchyGreen

open Set Complex MeasureTheory Filter Topology Metric Maximum

theorem iteratedFDeriv_correction_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [SMulCommClass ℝ ℂ E] {a : ℂ → E} {b w : ℝ}
    (n : ℕ) {M : ℕ → ℝ} (hM : ∀ j ≤ n, 0 ≤ M j) (hc : ContDiff ℝ n a)
    (ha : ∀ j ≤ n, ∀ z, ‖iteratedFDeriv ℝ j a z‖ ≤ M j * envelope b w z)
    (v : Fin n → ℂ) (z : ℂ) :
    iteratedFDeriv ℝ n (correction a) z v =
      correction (fun x => iteratedFDeriv ℝ n a x v) z := by
  cases n with
  | zero => simp
  | succ n =>
    have hc₁ : ContDiff ℝ 1 a := hc.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
    have h₀ : ∀ z, ‖a z‖ ≤ M 0 * envelope b w z := by
      simpa only [norm_iteratedFDeriv_zero] using ha 0 (by omega)
    have h₁ : ∀ z, ‖fderiv ℝ a z‖ ≤ M 1 * envelope b w z := by
      simpa only [norm_iteratedFDeriv_one] using ha 1 (by omega)
    have he : fderiv ℝ (correction a) = correction (fderiv ℝ a) :=
      funext fun z => (hasFDerivAt_correction (hM 0 (by omega)) h₀ (hM 1 (by omega)) h₁ hc₁ z).fderiv
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv] at hc
    have h' (j) (hj : j ≤ n) (z : ℂ) :
        ‖iteratedFDeriv ℝ j (fderiv ℝ a) z‖ ≤ M (j + 1) * envelope b w z := by
      rw [norm_iteratedFDeriv_fderiv]
      exact ha _ (by omega) z
    have H := iteratedFDeriv_correction_apply n (M := fun j => M (j + 1))
      (fun j hj => hM _ (by omega)) hc.2.2 h' (Fin.init v) z
    let f := fun x => iteratedFDeriv ℝ n (fderiv ℝ a) x (Fin.init v)
    let P := ∏ i, ‖Fin.init v i‖
    have hP : 0 ≤ P := by unfold P; positivity
    have hb (x : ℂ) : ‖f x‖ ≤ (M (n + 1) * P) * envelope b w x :=
      ((iteratedFDeriv ℝ n (fderiv ℝ a) x).le_opNorm _).trans
        ((mul_le_mul_of_nonneg_right (h' n le_rfl x) hP).trans_eq (mul_right_comm _ _ _))
    have hfc : Continuous f := by
      have := hc.2.2.continuous_iteratedFDeriv'
      unfold f
      fun_prop
    have hi := correction_integrable (mul_nonneg (hM (n + 1) le_rfl) hP) hb hfc z
    simp_rw [iteratedFDeriv_succ_apply_right, he]
    rw [H]
    change (correction f z) (v (Fin.last n)) = correction (fun x => f x (v (Fin.last n))) z
    rw [correction, correction, smul_apply, ContinuousLinearMap.integral_apply hi]
    rfl
termination_by n

/-- An ordered list of real coordinate directions. -/
def coord (i : Fin 2) : ℂ := ![1, I] i

lemma norm_le_coordinates {j : ℕ} (L : ContinuousMultilinearMap ℝ (fun _ : Fin j => ℂ) ℂ) :
    ‖L‖ ≤ ∑ u : Fin j → Fin 2, ‖L (coord ∘ u)‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  let c := fun i => ![(v i).re, (v i).im]
  have hv : v = fun i => ∑ k : Fin 2, c i k • coord k := by
    funext i
    simp [Fin.sum_univ_two, c, coord]
  have hc (i) (k : Fin 2) : ‖c i k‖ ≤ ‖v i‖ := by
    fin_cases k
    · exact abs_re_le_norm _
    · exact abs_im_le_norm _
  calc
    ‖L v‖ = ‖∑ u : Fin j → Fin 2, L (fun i => c i (u i) • coord (u i))‖ := by
      conv_lhs => rw [hv, L.map_sum]
    _ ≤ ∑ u : Fin j → Fin 2, ‖L (fun i => c i (u i) • coord (u i))‖ := norm_sum_le _ _
    _ ≤ _ := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun u _ => ?_
      rw [L.map_smul_univ, norm_smul, norm_prod, mul_comm]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      gcongr with i
      exact hc i (u i)

/-- Bounds on individual partial derivatives suffice, with precisely the same individual
constants (5.30). -/
theorem correction_partials {a : ℂ → ℂ} {b w : ℝ} (n : ℕ) (hw : 0 ≤ w)
    {M : (j : ℕ) → (Fin j → Fin 2) → ℝ} (hM : ∀ j ≤ n, ∀ u, 0 ≤ M j u)
    (hc : ContDiff ℝ n a)
    (ha : ∀ j ≤ n, ∀ u z, ‖iteratedFDeriv ℝ j a z (coord ∘ u)‖ ≤ M j u * envelope b w z) :
    ContDiff ℝ n (correction a) ∧ ∀ j ≤ n, ∀ u,
      (∀ z, ‖iteratedFDeriv ℝ j (correction a) z (coord ∘ u)‖ ≤
        (2 + w / Real.pi) * M j u * Real.exp (-b)) ∧
      Tendsto (fun z => iteratedFDeriv ℝ j (correction a) z (coord ∘ u))
        (comap Complex.re atTop) (𝓝 0) := by
  let K := fun j => ∑ u, M j u
  have hK : ∀ j ≤ n, 0 ≤ K j := fun j hj => Finset.sum_nonneg fun u _ => hM j hj u
  have hb : ∀ j ≤ n, ∀ z, ‖iteratedFDeriv ℝ j a z‖ ≤ K j * envelope b w z := by
    intro j hj z
    refine (norm_le_coordinates _).trans ?_
    rw [show K j = ∑ u, M j u from rfl, Finset.sum_mul]
    exact Finset.sum_le_sum fun u _ => ha j hj u z
  refine ⟨(correction_derivatives n hw hK hc hb).1, ?_⟩
  intro j hj u
  have he := iteratedFDeriv_correction_apply j (fun k hk => hK k (hk.trans hj))
    (hc.of_le (by exact_mod_cast hj)) (fun k hk => hb k (hk.trans hj)) (coord ∘ u)
  simp_rw [he]
  exact ⟨correction_bound hw (hM j hj u) (ha j hj u), correction_tendsto hw (hM j hj u) (ha j hj u)⟩

end Hilbert16.CauchyGreen

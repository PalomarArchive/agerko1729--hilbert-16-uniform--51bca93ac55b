module

public import Hilbert16.Interior.JetOrder

@[expose] public section

/-! # Uniform thresholds and absolute bounds for the retaining branch (§12.14) -/

noncomputable section
open Set Metric
namespace Hilbert16.Interior.Scalar

variable {m : ℕ}

/-- The field before division by the nonzero inner scale. -/
def child (a : Coeff m) (f : ℂ → ℂ) (L γ : ℂ) (t : ℂ) :=
  L*(state a t + f t) - γ*t

theorem child_eq {L : ℂ} (hL : L ≠ 0) (γ : ℂ) (a : Coeff m) (f : ℂ → ℂ) :
    child a f L γ = fun t => L*reduced a f (γ/L) t := by
  funext t
  change L*_ - γ*t = L*(_ - γ/L*t)
  rw [mul_sub,← mul_assoc,mul_div_cancel₀ _ hL]
  rfl

structure Regimes (m : ℕ) (A B c C : ℝ) (a : Coeff m) (f : ℂ → ℂ) (z L γ : ℂ) : Prop where
  small : ‖γ/L‖ < A → c*‖L‖ ≤ mass (m+1) (child a f L γ) z
  large : B < ‖γ/L‖ → ‖γ‖/2 ≤ ‖iteratedDeriv 1 (child a f L γ) z‖
  middle : A ≤ ‖γ/L‖ → ‖γ/L‖ ≤ B →
    γ ≠ 0 ∧ ‖L‖ ≤ ‖γ‖/A ∧ ‖L‖/2 ≤ ‖iteratedDeriv (m+2) (child a f L γ) z‖ ∧
      mass (m+2) (child a f L γ) z ≤ C*‖γ‖

theorem estimates {A B c C H : ℝ} (hA : 0 < A) (hB : 2*(C+1) ≤ B) (hc : A*(H+1) ≤ c/4)
    (_hC : 0 ≤ C) {a : Coeff m} {z L γ : ℂ} (hL : L ≠ 0) (hz : ‖z‖ ≤ H)
    (hl : c ≤ mass (m+1) (state a) z) (hu : mass (m+2) (state a) z ≤ C)
    {f : ℂ → ℂ} (hf : AnalyticAt ℂ f z) (h₁ : mass (m+2) f z ≤ c/4) (h₂ : mass (m+2) f z ≤ 1/2) :
    Regimes m A B (c/2) ((C+1+B*(H+1))/A) a f z L γ := by
  let η := γ/L
  have hp : 0 < ‖L‖ := norm_pos_iff.mpr hL
  have hr : ‖L‖*‖η‖ = ‖γ‖ := by simp only [η,norm_div,mul_div_cancel₀ _ hp.ne']
  have hmul {u : ℝ} (h : ‖η‖ ≤ u) : ‖η‖*(‖z‖+1) ≤ u*(H+1) :=
    mul_le_mul h (by linarith) (by positivity) ((norm_nonneg _).trans h)
  have hm (j) : mass j (child a f L γ) z = ‖L‖ * mass j (reduced a f η) z := by
    rw [child_eq hL,mass_mul]
  have hj (j) : ‖iteratedDeriv j (child a f L γ) z‖ = ‖L‖ * ‖iteratedDeriv j (reduced a f η) z‖ := by
    rw [child_eq hL,iteratedDeriv_const_mul_field,norm_mul]
  constructor
  · intro h
    have ht : c/2 ≤ mass (m+1) (reduced a f η) z := by
      have hm := mass_mono (f := f) (z := z) (show m+1 ≤ m+2 by omega)
      linarith [reduced_lower (a := a) (η := η) hf,hmul h.le]
    rw [hm,mul_comm (c/2)]
    exact mul_le_mul_of_nonneg_left ht hp.le
  · intro h
    change B < ‖η‖ at h
    have ht : ‖η‖/2 ≤ ‖iteratedDeriv 1 (reduced a f η) z‖ := by
      linarith [reduced_large (a := a) (η := η) hf]
    rw [hj,← hr,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ht hp.le
  intro h h'
  have hn : γ ≠ 0 := by intro he; simp [he] at h; linarith
  have hl' : ‖L‖ ≤ ‖γ‖/A := (le_div_iff₀ hA).mpr ((mul_le_mul_of_nonneg_left h hp.le).trans_eq hr)
  have ht : 1/2 ≤ ‖iteratedDeriv (m+2) (reduced a f η) z‖ := by
    linarith [reduced_top (a := a) (η := η) hf]
  have hb : mass (m+2) (reduced a f η) z ≤ C+1+B*(H+1) := by
    linarith [reduced_upper (a := a) (η := η) hf,hmul h']
  refine ⟨hn,hl',?_,?_⟩
  · rw [hj]
    linarith [mul_le_mul_of_nonneg_left ht hp.le]
  rw [hm]
  calc
    _ ≤ (‖γ‖/A)*(C+1+B*(H+1)) := mul_le_mul hl' hb
      (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem thresholds {K : Set (Coeff m)} (hk : IsCompact K) (hn : (0 : Coeff m) ∉ K)
    {H r : ℝ} (hH : 0 ≤ H) (hr : 0 < r) :
    ∃ A > 0, ∃ B > A, ∃ c > 0, ∃ C > 0, ∃ ε > 0, ∀ a ∈ K, ∀ z : ℂ, ‖z‖ ≤ H →
      ∀ (f : ℂ → ℂ), AnalyticOnNhd ℂ f (closedBall z r) → (∀ t ∈ sphere z r, ‖f t‖ ≤ ε) →
      ∀ L γ : ℂ, L ≠ 0 → Regimes m A B c C a f z L γ := by
  obtain ⟨c,hc,C,hC,h⟩ := depressed_bounds hk hn (isCompact_closedBall (0:ℂ) H)
  let A := c/4/(H+1)
  let B := A + 2*(C+1)
  have hA : 0 < A := by unfold A; positivity
  have hB : A < B := by unfold B; linarith
  have hp : 0 < B := hA.trans hB
  have hb : 2*(C+1) ≤ B := by unfold B; linarith
  have ha : A*(H+1) ≤ c/4 := (div_mul_cancel₀ _ (by positivity : H+1 ≠ 0)).le
  obtain ⟨ε,hε,he⟩ := small_mass (m+2) hr (by positivity : 0 < min (c/4) (1/2))
  refine ⟨A,hA,B,hB,c/2,by positivity,(C+1+B*(H+1))/A,by positivity,ε,hε,?_⟩
  intro a ha' z hz f hf h₀ L γ hL
  obtain ⟨hl,hu⟩ := h a ha' z (mem_closedBall_zero_iff.mpr hz)
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp (he f z hf h₀)
  exact estimates hA hb ha hC.le hL hz hl hu (hf z (mem_closedBall_self hr.le)) h₁ h₂

end Hilbert16.Interior.Scalar

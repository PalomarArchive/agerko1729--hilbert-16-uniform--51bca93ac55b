module

public import Hilbert16.Elimination.Rescale

@[expose] public section

/-!
# Visibility of the centre at exact zeros (Lemma 8.10)

A uniform lower bound for one of the scaled coefficients follows
directly from the exact Lagrange remainder. The index attaining
that bound may change from one point to the next.
-/

noncomputable section
open Filter Set Topology
namespace Hilbert16.Elimination

variable {X : Type*} {l : Filter X} {m : ℕ}

def size (m : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (m-1), |x^j / j.factorial|

theorem value_large {b : ℕ → ℝ} {g x δ : ℝ} (hz : value m g b x = 0)
    (he : δ * size m x < |g*x^m/m.factorial|) : ∃ j < m-1, δ ≤ |b j| := by
  by_contra! hn
  have h : g*x^m/m.factorial = -(∑ j ∈ Finset.range (m-1), b j*x^j/j.factorial) :=
    eq_neg_of_add_eq_zero_left hz
  apply he.not_ge
  rw [h,abs_neg,size,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [mul_div_assoc,abs_mul]
  exact mul_le_mul_of_nonneg_right (hn j (Finset.mem_range.mp hj)).le (abs_nonneg _)

theorem large_mass {b : ℕ → ℝ} {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (h : ∃ j < m-1, δ ≤ |b j|) : δ^(2*m.factorial) ≤ mass m b := by
  obtain ⟨j,hj,hb⟩ := h
  have he : power m j ≤ 2*m.factorial := Nat.mul_le_mul_left _ (Nat.div_le_self _ _)
  exact (pow_le_pow_of_le_one hd hd' he).trans ((pow_le_pow_left₀ hd hb _).trans (member_le_mass hj))

theorem Centre.visible (D : Centre l m) (he : ∀ᶠ x in l, D.field x = 0 ∧ D.w x ≠ 0) :
    ∃ δ κ : ℝ, 0 < δ ∧ 0 < κ ∧ ∀ᶠ x in l,
      (∃ j < m-1, δ ≤ |quotients m (D.c x) (D.w x) j|) ∧ κ * |D.w x|^(2*m.factorial) ≤ D.H x := by
  obtain ⟨a,b,ha,hb,hE⟩ := D.expand
  let A := size m D.g⁻¹
  let B := |D.g * D.g⁻¹^m / m.factorial|
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hB : 0 < B := abs_pos.mpr (div_ne_zero
    (mul_ne_zero D.hg (pow_ne_zero _ (inv_ne_zero D.hg))) (by positivity))
  let δ := B/(A+B+1)
  have hδ : 0 < δ := div_pos hB (by linarith)
  have hδ' : δ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hδA : δ*A < B := by
    have he : δ*(A+B+1) = B := div_mul_cancel₀ B (by linarith)
    nlinarith
  have h₁ : Tendsto (fun x => size m (a x)⁻¹) l (𝓝 A) :=
    tendsto_finsetSum _ fun j _ => (((ha.inv₀ D.hg).pow j).div_const _).abs
  have h₂ : Tendsto (fun x => |b x * (a x)⁻¹^m / m.factorial|) l (𝓝 B) :=
    ((hb.mul ((ha.inv₀ D.hg).pow m)).div_const _).abs
  refine ⟨δ,δ^(2*m.factorial),hδ,pow_pos hδ _,?_⟩
  filter_upwards [he,hE,((h₁.const_mul δ).eventually_lt h₂ hδA)] with x hx he' hlt
  have hv : value m (b x) (quotients m (D.c x) (D.w x)) (a x)⁻¹ = 0 := by
    rw [← one_div,← div_self hx.2,div_right_comm,← value_rescale,← he',hx.1,zero_div]
  have h := value_large hv hlt
  refine ⟨h,?_⟩
  have hm := large_mass hδ.le hδ' h
  have heven : Even (2*m.factorial) := ⟨_,two_mul _⟩
  rw [mass_rescale,← heven.pow_abs (D.w x)] at hm
  exact (le_div_iff₀ (pow_pos (abs_pos.mpr hx.2) _)).mp hm

/-- The coefficient width controls the transverse coordinate. -/
theorem Centre.width (D : Centre l m) (he : ∀ᶠ x in l, D.field x = 0 ∧ D.w x ≠ 0)
    {s : X → ℝ} {C : ℝ} (hu : ∀ᶠ x in l, D.H x ≤ C * |s x|^(2*m.factorial)) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ x in l, s x ≠ 0 ∧ |D.w x| ≤ B * |s x| := by
  obtain ⟨_,κ,_,hk,h⟩ := D.visible he
  let B := max 1 (C/κ)
  have hB : 1 ≤ B := le_max_left _ _
  have hm : 2*m.factorial ≠ 0 := by positivity
  refine ⟨B,lt_of_lt_of_le zero_lt_one hB,?_⟩
  filter_upwards [he,h,hu] with x hx hl hu
  have hv : κ * |D.w x|^(2*m.factorial) ≤ C * |s x|^(2*m.factorial) := hl.2.trans hu
  have heq : |D.w x|^(2*m.factorial) ≤ (B*|s x|)^(2*m.factorial) := by
    rw [mul_pow]
    apply le_trans _ (mul_le_mul_of_nonneg_right
      ((le_max_right 1 (C/κ)).trans (le_self_pow₀ hB hm)) (by positivity))
    rw [div_mul_eq_mul_div,le_div_iff₀ hk,mul_comm]
    exact hv
  have hle := (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) hm).mp heq
  refine ⟨fun hs => ?_,hle⟩
  rw [hs,abs_zero,mul_zero] at hle
  exact (abs_pos.mpr hx.2).not_ge hle

end Hilbert16.Elimination

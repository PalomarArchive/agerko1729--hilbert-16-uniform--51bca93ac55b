module

public import Hilbert16.Defects.Comparison

@[expose] public section

/-! Transport of the two pointwise comparisons to the specified target.
The central exponent is independent of the request constant K (§5.17). -/

noncomputable section

namespace Hilbert16.Defects

open Set Filter Topology

def shift (M c ρ : ℝ) := max 0 (Real.log (M / (ρ * c)))

def capacity (M C : ℝ) := max (Real.exp (M * C)) (M ^ 2 * Real.exp (C + Real.exp 2))

lemma capacity_pos (M C : ℝ) : 0 < capacity M C :=
  (Real.exp_pos _).trans_le (le_max_left _ _)

def exponent (M c ρ : ℝ) := 1 / (4 * capacity M (shift M c ρ))

lemma exponent_pos (M c ρ : ℝ) : 0 < exponent M c ρ :=
  div_pos one_pos (mul_pos (by norm_num) (capacity_pos _ _))

def collarFactor (K R c ρ : ℝ) :=
  (Real.exp (1 + shiftCost (shift K c ρ) R) + 1) * (factor K + 1)

lemma collarFactor_pos (K R c ρ : ℝ) : 0 < collarFactor K R c ρ := by
  have := factor_nonneg K
  unfold collarFactor
  positivity

namespace Weight.Core

variable {S : Set ℝ} {K M : ℝ} {N : ℕ} {A : Point S K} {H : Weight A N}
  (h : H.Core M) {R c ρ v a : ℝ}

include h

lemma collar (hR : 0 ≤ R) (hc : 0 < c) (hρ : 0 < ρ) (hv : v ∈ S)
    (hw : shift K c ρ + Real.log (1 + A.τ.val v ^ 2) ≤ Real.sqrt (A.τ.val v) / 8)
    (hg : 2 * R ≤ A.τ.val v ^ 2)
    (hm : ∀ y, 0 ≤ y → y ≤ 2 * A.τ.val A.u → 2 * R * y ^ (9 / 8 : ℝ) ≤ major (A.τ.val A.u))
    (hs : A.g.speed v ≤ R * A.τ.speed v)
    (ha : c * Real.exp (A.τ.val v) * A.g.speed v / (A.g.speed v + A.τ.speed v) ≤ a)
    (hr : ρ * a ≤ A.x) : A.x * A.g.weight v ≤ collarFactor K R c ρ * H.U := by
  let C := shift K c ρ
  have hp := shift_of_relevant hc A.K_pos hρ (A.g.speed_pos hv) (A.τ.speed_pos hv) ha hr A.upper'
  have hshift : A.τ.val v - A.τ.val A.u ≤ C + Real.log (1 + A.τ.speed v / A.g.speed v) :=
    hp.trans (add_le_add_left (le_max_right _ _) _)
  obtain ⟨ht,_,hd⟩ := bounded_transport A.τ A.g (show 0 ≤ C from le_max_left _ _) hR
    A.convex A.hu hv hs hshift hw hg
  have h₁ : 0 ≤ (factor K + 1) * H.U := H.pos.le.trans H.U_le
  rw [collarFactor, mul_assoc]
  rcases h.regimes with h | ⟨h,h',_⟩
  · calc
      _ ≤ A.x * (Real.exp (1 + shiftCost C R) * A.g.weight A.u) :=
        mul_le_mul_of_nonneg_left hd A.nonneg
      _ = Real.exp (1 + shiftCost C R) * (A.x * A.g.weight A.u) := by ring
      _ ≤ Real.exp (1 + shiftCost C R) * ((factor K + 1) * H.U) :=
        mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) h₁
  have hspeed := hs.trans (mul_le_mul_of_nonneg_left (A.τ.upper v hv) hR)
  have hsmall : A.g.val v ≤ H.R / 2 := by
    linarith [A.g.lower v hv, hm _ (A.τ.pos hv).le ht]
  have hgap : A.g.weight v ≤ Real.exp (H.R / 2) :=
    (div_le_self (Real.exp_pos _).le (A.g.fast hv)).trans (Real.exp_le_exp.mpr hsmall)
  exact (((mul_le_mul_of_nonneg_left hgap A.nonneg).trans h).trans H.U_le).trans
    (le_mul_of_one_le_left h₁ (le_add_of_nonneg_left (Real.exp_pos _).le))

lemma central (hM : 0 < M) (hc : 0 < c) (hρ : 0 < ρ) (hv : v ∈ S)
    (hw : Real.log (1 + A.τ.val A.u ^ 2) ≤ Real.sqrt (A.τ.val A.u) / 8)
    (hadj : ∀ x ∈ S, A.g.speed x ≤ M * A.g.val x * A.τ.speed x)
    (hx : A.x ≤ M * Real.exp (A.τ.val A.u) * A.η)
    (ha : c * Real.exp (A.τ.val v) ≤ a) (hr : ρ * a ≤ A.x) :
    A.x * Real.exp (2 * exponent M c ρ * A.g.val v) ≤ 16 * (factor K + 1) * H.U := by
  let C := shift M c ρ
  have hC : 0 ≤ C := le_max_left _ _
  have hshift : A.τ.val v - A.τ.val A.u ≤ C + Real.log A.η :=
    (shift_of_central hc hM hρ A.cos_pos ha hr hx).trans (add_le_add_left (le_max_right _ _) _)
  have hexp {Z : ℝ} (hZ : A.g.val v ≤ capacity M C * Z) :
      Real.exp (2 * exponent M c ρ * A.g.val v) ≤ Real.exp (Z / 2) := by
    apply Real.exp_le_exp.mpr
    have hp := capacity_pos M C
    change 2 * (1 / (4 * capacity M C)) * A.g.val v ≤ Z / 2
    field_simp
    linarith
  rcases h.regimes with h | ⟨h,h',L,he⟩
  · have ht := central_transport A.τ A.g hM.le hC A.convex A.hu hv hadj
      (by linarith [Real.log_nonpos A.cos_pos.le A.cos_le])
    have hgap := hexp (ht.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (A.g.pos A.hu).le))
    linarith [mul_le_mul_of_nonneg_left (hgap.trans (A.g.exp_weight A.hu)) A.nonneg]
  have hr' : 0 ≤ H.R := by linarith [major_lower A.one_le_τ, A.one_le_τ]
  have ht := L.central he hv hC hshift hw
  have hgap := hexp (ht.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hr'))
  linarith [H.U_le, H.pos, mul_le_mul_of_nonneg_left hgap A.nonneg]

/-- This gain holds throughout the support, even without a relevant target. -/
lemma growth : A.x * Real.exp (min (A.g.val A.u / 2) (A.τ.val A.u)) ≤
    16 * (factor K + 1) * H.U := by
  rcases h.regimes with h | ⟨h,h',_⟩
  · have hgap := (Real.exp_le_exp.mpr (min_le_left (A.g.val A.u / 2) (A.τ.val A.u))).trans
      (A.g.exp_weight A.hu)
    linarith [mul_le_mul_of_nonneg_left hgap A.nonneg]
  have ht := (min_le_right (A.g.val A.u / 2) _).trans ((major_lower A.one_le_τ).trans h')
  linarith [H.U_le, H.pos, mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht) A.nonneg]

end Weight.Core
end Hilbert16.Defects


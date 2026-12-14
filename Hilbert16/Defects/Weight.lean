module

public import Hilbert16.Defects.Secondary

@[expose] public section

/-! Estimates applying both to a junction and a cutoff. -/

noncomputable section

namespace Hilbert16.Defects

open Set Filter Topology

/-- R is the real part of the dependent coordinate and β the secondary
cosine. For a junction, R = F and β is the inverse junction rate. -/
structure Weight {S : Set ℝ} {K : ℝ} (A : Point S K) (N : ℕ) where
  F : ℝ
  R : ℝ
  β : ℝ
  secondary : Secondary A N F β

def factor (K : ℝ) := 18 * K ^ 2 * Real.exp (K ^ 3)

namespace Weight

variable {S : Set ℝ} {K : ℝ} {A : Point S K} {N : ℕ} (H : Weight A N)

def U := Real.exp H.R * H.β

lemma pos : 0 < H.U := mul_pos (Real.exp_pos _) H.secondary.pos

lemma lower : A.τ.val A.u ≤ H.F := A.τ_le_T.trans H.secondary.lower
lemma one_le : 1 ≤ H.F := A.one_le_τ.trans H.lower

def Loss : Prop := Real.log K + (N : ℝ) * Real.log H.F ≤ force H.F ∧
  K ^ 3 + force H.F ≤ H.F / 2

lemma gain (h : H.Loss) : Real.exp (H.R - force H.F) ≤ H.U := by
  rw [U, ← Real.exp_log H.secondary.pos, ← Real.exp_add, Real.exp_le_exp]
  linarith [h.1, H.secondary.log_loss]

lemma small_envelope (h : H.Loss) (hR : H.F - K ^ 3 ≤ H.R) :
    Real.exp (A.τ.val A.u / 2) ≤ H.U :=
  (Real.exp_le_exp.mpr (by linarith [H.lower, h.2])).trans (H.gain h)

lemma small_weight (hR : H.F - K ^ 3 ≤ H.R) :
    K * (A.η * Real.exp A.T / A.g.speed A.u) ≤ factor K * H.U := by
  have hK := A.K_pos
  have hβ := H.secondary.pos
  have hp := A.g.speed_pos A.hu
  have he : Real.exp H.F ≤ Real.exp (K ^ 3) * Real.exp H.R := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  calc
    _ ≤ K * ((18 * K * H.β * A.g.speed A.u * Real.exp (H.F - A.T)) *
        Real.exp A.T / A.g.speed A.u) := by gcongr; exact H.secondary.angular
    _ = 18 * K ^ 2 * H.β * Real.exp H.F := by
      rw [Real.exp_sub]
      field_simp
    _ ≤ 18 * K ^ 2 * H.β * (Real.exp (K ^ 3) * Real.exp H.R) := by gcongr
    _ = _ := by unfold U factor; ring

lemma small_ratio (hR : H.F - K ^ 3 ≤ H.R) :
    A.x * A.g.weight A.u ≤ factor K * H.U := calc
  _ ≤ (K * Real.exp (A.τ.val A.u) * A.η) * A.g.weight A.u :=
    mul_le_mul_of_nonneg_right A.upper (A.g.weight_pos A.hu).le
  _ = K * (A.η * Real.exp A.T / A.g.speed A.u) := by rw [Point.T, Real.exp_add, Rate.weight]; ring
  _ ≤ _ := H.small_weight hR

lemma small_tube (hR : H.F - K ^ 3 ≤ H.R) (hη : 1 ≤ K * A.η) :
    A.V ≤ factor K * H.U := by
  have hp := A.g.speed_pos A.hu
  calc
    _ ≤ Real.exp A.T / A.g.speed A.u := by
      unfold Point.V
      gcongr
      exact le_add_of_nonneg_left (A.τ.speed_pos A.hu).le
    _ ≤ (K * A.η) * (Real.exp A.T / A.g.speed A.u) :=
      le_mul_of_one_le_left (by positivity) hη
    _ = K * (A.η * Real.exp A.T / A.g.speed A.u) := by ring
    _ ≤ _ := H.small_weight hR

lemma large_envelope (h : H.Loss) (hR : 8 * force H.F ≤ H.R)
    (hm : A.τ.val A.u ≤ force H.F) :
    Real.exp (A.τ.val A.u / 2) ≤ H.U :=
  (Real.exp_le_exp.mpr (by linarith [A.one_le_τ])).trans (H.gain h)

lemma large_ratio (h : H.Loss) (hR : 8 * force H.F ≤ H.R)
    (hm : A.τ.val A.u ≤ force H.F) : A.x * Real.exp (H.R / 2) ≤ H.U := by
  have hl : Real.log K ≤ force H.F :=
    (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg H.one_le))).trans h.1
  calc
    _ ≤ (K * Real.exp (A.τ.val A.u)) * Real.exp (H.R / 2) :=
      mul_le_mul_of_nonneg_right A.upper' (Real.exp_pos _).le
    _ = Real.exp (Real.log K + A.τ.val A.u + H.R / 2) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log A.K_pos]
    _ ≤ Real.exp (H.R - force H.F) := by rw [Real.exp_le_exp]; linarith [A.one_le_τ]
    _ ≤ H.U := H.gain h

lemma large_tube (h : H.Loss) (hR : 8 * force H.F ≤ H.R) (hm : A.T ≤ force H.F) :
    A.V ≤ H.U := calc
  _ ≤ Real.exp A.T := div_le_self (Real.exp_pos _).le (by linarith [A.τ.fast A.hu, A.g.fast A.hu])
  _ ≤ Real.exp (H.R - force H.F) := Real.exp_le_exp.mpr (by linarith [A.one_le_T])
  _ ≤ _ := H.gain h

end Weight
end Hilbert16.Defects

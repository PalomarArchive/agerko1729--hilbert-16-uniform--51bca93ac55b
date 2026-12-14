module

public import Hilbert16.Defects.Weight
public import Hilbert16.Defects.LaterTransport

@[expose] public section

/-! Leading real parts for cutoff defects (§§5.8–5.13). -/

noncomputable section

namespace Hilbert16.Defects

open Set Filter Topology

variable {S : Set ℝ} {K : ℝ} {N : ℕ} {A : Point S K} {H : Weight A N}

/-- The phase factor for the later case can be taken to be the larger of the
current cosine and the relative speed of the gap to the later logarithm. -/
inductive Leading (A : Point S K) (N : ℕ) (h : Rate S) (q : ℝ) : Prop where
  | early (order : A.T ≤ h.val A.u) (poly : 1 ≤ K * q * h.val A.u ^ N)
  | equal (same : h = A.τ) (angle : A.η ≤ q) (poly : 1 ≤ K * q * h.val A.u ^ N)
  | later (J : Rate S) (gap : ∀ x ∈ S, A.τ.val x = h.val x + J.val x)
      (rate : A.τ.speed A.u = h.speed A.u + J.speed A.u)
      (angle : A.η ≤ q) (relative : J.speed A.u ≤ q * A.τ.speed A.u)

variable {h : Rate S} {q : ℝ}

/-- A polynomial lower bound in the *leading* logarithm. Either the relative
speed is at least one half or the current speed is at most twice the leading one. -/
lemma Leading.poly (L : Leading A N h q) (hN : 2 ≤ N) : 1 ≤ K * q * h.val A.u ^ N := by
  cases L with
  | early _ h => exact h
  | equal _ _ h => exact h
  | later J _ hs hη hq =>
    have hK := A.const
    have hh : 1 ≤ h.val A.u := by linarith [h.large A.u A.hu]
    have hp := A.cos_pos.trans_le hη
    have hm := A.τ.speed_pos A.hu
    by_cases hr : 1 / 2 ≤ q
    · exact one_le_mul_of_one_le_of_one_le (by nlinarith) (one_le_pow₀ hh)
    have ht : A.τ.speed A.u ≤ 2 * h.speed A.u := by
      linarith [mul_le_mul_of_nonneg_right (le_of_not_ge hr) hm.le]
    calc
      1 ≤ q * A.τ.speed A.u := (J.fast A.hu).trans hq
      _ ≤ q * (2 * h.speed A.u) := by gcongr
      _ ≤ q * (2 * (h.val A.u ^ N)) := by
        gcongr
        exact (h.upper_sq A.hu).trans (pow_le_pow_right₀ hh hN)
      _ ≤ _ := by rw [← mul_assoc, mul_comm q]; gcongr

lemma Leading.transport (L : Leading A N h q) (hne : ¬ A.T ≤ h.val A.u)
    (hq : 0 < q) (hq' : q ≤ 1) {v C : ℝ} (hv : v ∈ S) (hC : 0 ≤ C)
    (hshift : A.τ.val v - A.τ.val A.u ≤ C + Real.log A.η)
    (hwin : Real.log (1 + A.τ.val A.u ^ 2) ≤ Real.sqrt (A.τ.val A.u) / 8) :
    Real.exp (h.val v) ≤ Real.exp (C + Real.exp 2) * q * Real.exp (h.val A.u) := by
  cases L with
  | early h _ => exact (hne h).elim
  | equal h hη _ =>
    subst h
    rw [← Real.exp_log hq, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith [Real.log_le_log A.cos_pos hη, Real.exp_pos 2]
  | later J hJ _ hη hr =>
    apply later_transport A.τ h J hC A.convex A.hu hv hJ hq hq' hr _ hwin
    linarith [Real.log_le_log A.cos_pos hη]

/-- Input estimates at a cutoff point. F = fʳ(u) and R = Re fʳ(u + it);
h is the logarithm of the leading exponential in fʳ. -/
structure Cutoff (H : Weight A N) (M : ℝ) where
  h : Rate S
  q : ℝ
  pos : 0 < q
  le_one : q ≤ 1
  leading : Leading A N h q
  upper : H.F ≤ K * Real.exp (h.val A.u)
  lower : Real.exp (h.val A.u) ≤ K * H.F
  target : ∀ x ∈ S, A.g.val x ≤ M * Real.exp (h.val x)
  dominant : q * Real.exp (h.val A.u) ≤ K * H.R
  fixed : ¬ A.T ≤ h.val A.u → q * Real.exp (h.val A.u) ≤ M * H.R
  taylor : A.T ≤ h.val A.u ∨ H.F - H.R ≤ K * H.F ^ (9 / 8 : ℝ) * A.t ^ 2

namespace Cutoff
variable {M : ℝ} (L : Cutoff H M)

lemma exp_bound (hN : 2 ≤ N) : Real.exp (L.h.val A.u) ≤ K ^ 2 * L.h.val A.u ^ N * H.R := by
  have hp := A.K_pos
  have hh := L.h.pos A.hu
  calc
    _ ≤ (K * L.q * L.h.val A.u ^ N) * Real.exp (L.h.val A.u) :=
      le_mul_of_one_le_left (Real.exp_pos _).le (L.leading.poly hN)
    _ = (K * L.h.val A.u ^ N) * (L.q * Real.exp (L.h.val A.u)) := by ring
    _ ≤ (K * L.h.val A.u ^ N) * (K * H.R) := mul_le_mul_of_nonneg_left L.dominant (by positivity)
    _ = _ := by ring

lemma central (hne : ¬ A.T ≤ L.h.val A.u) {C v : ℝ} (hv : v ∈ S) (hC : 0 ≤ C)
    (hshift : A.τ.val v - A.τ.val A.u ≤ C + Real.log A.η)
    (hwin : Real.log (1 + A.τ.val A.u ^ 2) ≤ Real.sqrt (A.τ.val A.u) / 8) :
    A.g.val v ≤ M ^ 2 * Real.exp (C + Real.exp 2) * H.R := by
  have ht := L.leading.transport hne L.pos L.le_one hv hC hshift hwin
  have hM := pos_of_mul_pos_left ((A.g.pos hv).trans_le (L.target v hv)) (Real.exp_pos _).le
  calc
    _ ≤ M * Real.exp (L.h.val v) := L.target v hv
    _ ≤ M * (Real.exp (C + Real.exp 2) * L.q * Real.exp (L.h.val A.u)) :=
      mul_le_mul_of_nonneg_left ht hM.le
    _ ≤ M * (Real.exp (C + Real.exp 2) * (M * H.R)) := by
      rw [mul_assoc (Real.exp _)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (L.fixed hne) (Real.exp_pos _).le)
        hM.le
    _ = _ := by ring

end Cutoff

/-- A junction has R = F. Cutoffs carry their leading and secondary indices
and the vertical error estimate. -/
def Weight.Valid (H : Weight A N) (M : ℝ) : Prop := H.R = H.F ∨ Nonempty (Cutoff H M)

end Hilbert16.Defects

module

public import Hilbert16.Transfer.Sector.TaylorError

@[expose] public section

/-! Uniformly controlled finite perturbations of a near-identity
coordinate. -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Transfer.Sector.LogCircle
variable {x y v z a : ℂ} {B : ℝ}
namespace Series
variable {F H : ℕ → ℂ → ℂ} {k : ℕ}

def readings (F : ℕ → ℂ → ℂ) (k : ℕ) (x z : ℂ) := eval (fun j => F j z) k x
def diff (F H : ℕ → ℂ → ℂ) (a z : ℂ) (j : ℕ) := F j z-H j a
def ratio (F H : ℕ → ℂ → ℂ) (a z : ℂ) (j : ℕ) := diff F H a z j/diff F H a z 0
def integrand (F H : ℕ → ℂ → ℂ) (a : ℂ) (j : ℕ) (z : ℂ) :=
  if j=0 then trace (F 0) (H 0 a) z else coeff (ratio F H a z) j

lemma expansion (he : diff F H a z 0 ≠ 0) :
    (readings F k x z-readings H k x a)/z =
      (diff F H a z 0/z) * (1+positive (ratio F H a z) k x) := by
  have hi : readings F k x z-readings H k x a=eval (diff F H a z) k x := by
    unfold readings eval diff
    simp only [mul_sub,Finset.sum_sub_distrib]
  have ht : positive (ratio F H a z) k x = positive (diff F H a z) k x / diff F H a z 0 := by
    unfold positive ratio
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => (mul_div_assoc _ _ _).symm
  rw [hi,eval_eq,ht]
  by_cases hz : z=0
  · simp [hz]
  field_simp

lemma terms_eq : readings (integrand F H a) k x z =
    trace (F 0) (H 0 a) z + eval (coeff (ratio F H a z)) k x := by
  rw [readings,eval_eq,eval_eq,coeff_zero,zero_add]
  refine congrArg₂ (·+·) rfl (Finset.sum_congr rfl (fun j hj => ?_))
  have hn : j≠0 := by have := Finset.mem_Icc.mp hj; omega
  simp only [integrand,ite_eq_right hn]

structure Stable (F : ℕ → ℂ → ℂ) (k : ℕ) (B : ℝ) : Prop where
  hol : ∀ j≤k,∀ z,‖z‖≤1 → AnalyticAt ℂ (F j) z
  bound : ∀ j≤k,∀ z,‖z‖≤1 → ‖F j z‖ ≤ B
  close : ∀ z,‖z‖≤1 → ‖F 0 z-z‖ ≤ 1/100

namespace Stable
variable (h : Stable F k B) (g : Stable H k B) (ha : ‖a‖ ≤ 1/8)
include h

lemma initial : Near (F 0) :=
  ⟨h.hol 0 (Nat.zero_le _),fun z hz => (h.close z hz).trans (by norm_num)⟩
lemma near (hx : ‖x‖ ≤ 1) (hs : k*B*‖x‖ ≤ 1/100) : Near (readings F k x) := by
  constructor
  · intro z hz
    exact Finset.analyticAt_fun_sum _ (fun j hj => analyticAt_const.mul (h.hol j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) z hz))
  intro z hz
  rw [readings,eval_eq,add_sub_right_comm]
  have hm := (positive_le (fun i hi => h.bound i hi z hz) hx).trans hs
  exact (norm_add_le _ _).trans (by linarith [h.close z hz])

include g ha
lemma separated (hz : z∈rim) : 1/5 ≤ ‖diff F H a z 0‖ := by
  unfold diff
  linarith [norm_sub_norm_le (F 0 z) (H 0 a),h.initial.rim_far hz,g.initial.room ha]
lemma nz (hz : z∈rim) : diff F H a z 0 ≠ 0 := norm_pos_iff.mp (by linarith [h.separated g ha hz])
lemma bounded (hb : 1 ≤ B) (hz : z∈rim) (j : ℕ) (hj : j≤k) : ‖ratio F H a z j‖ ≤ 10*B := by
  rw [ratio,norm_div,div_le_iff₀ (norm_pos_iff.mpr (h.nz g ha hz))]
  have hh := h.separated g ha hz
  unfold diff at hh ⊢
  linarith [mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ B),h.bound j hj z (rim_size hz),
    g.bound j hj a (by linarith),norm_sub_le (F j z) (H j a)]

end Stable
end Series
end Hilbert16.Transfer.Sector.LogCircle

module

public import Hilbert16.Transfer.Sector.Amplitude

@[expose] public section

/-! Gevrey estimates in ordinary factorial normalization,
uniform in the individual homogeneous powers. -/

noncomputable section
namespace Hilbert16.Transfer.Sector
open Set Filter Topology Metric
variable {f g : ℂ → ℂ} {z w v : ℂ} {Ω : Set ℂ} {M a b t x : ℝ}
variable {P : Plane} {D : Profile} {F G : Kernel} {k C r s u : ℝ}

open Gevrey
variable {n : ℕ}

def Kernel.unit (F : Kernel) (s : ℝ) (z : ℂ) := F.funOf z / power s z

lemma Kernel.unit_error (F : Kernel) (s : ℝ) (hz : z ≠ 0) (j : ℕ) :
    F.unit s z - sum (fun i => F.coeff i * z⁻¹^i) j = F.error s j z / power s z := by
  simp only [Kernel.unit,Kernel.error,Pi.sub_apply,sub_div,Kernel.poly,sum,Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Kernel.term,power_sub,power_nat _ hz,inv_pow]
  field_simp [power_nz]

namespace Valid
variable (h : Valid P D k C F M)
include h

lemma unit_hol (hz : z ∈ P.region) : AnalyticAt ℂ (F.unit D.exp) z :=
  (h.hol _ hz).div (power_hol _ hz) (power_nz _ _)

lemma unit_coef (ha : 0 ≤ a) (n j : ℕ) :
    ‖F.coeff j‖ ≤ major (3*M*D.reserve k a n) (48*k*C) j := by
  have hv := h.size
  have hm := h.nonneg
  have hk := h.shift
  have hh : Real.exp D.size ≤ D.reserve k a n := by
    unfold Profile.reserve; rw [Real.exp_le_exp]
    have hd := D.size_pos
    have hu := le_mul_of_one_le_left hd hk
    have hp := mul_nonneg (zero_le_one.trans hk) (Nat.cast_nonneg (α:=ℝ) n)
    linarith [mul_nonneg (zero_le_one.trans hk) (sq_nonneg (a+1))]
  have := (Real.exp_pos _).trans_le hh
  refine ((h.coeff j).trans (mul_le_mul_of_nonneg_left (D.budget_factorial h.pos j) hm)).trans ?_
  unfold major
  rw [← mul_assoc M,← mul_assoc M]
  gcongr <;> linarith

theorem unit_estimate (hs : 0 ≤ s) (hs' : s ≤ 1) (ha : 0 ≤ a)
    (hd : D.high ≤ s*n+a) (hz : z ∈ P.region) (j : ℕ) :
    ‖F.unit D.exp z - sum (fun i => F.coeff i * z⁻¹^i) j‖ ≤
      major (3*M*D.reserve k a n*growth s n z) (48*k*C/‖z‖) j := by
  have hv := h.size
  have hm := h.nonneg
  have hk := h.shift
  have hu := D.normalized hk hs hs' ha hd hz
  have hp := norm_pos_iff.mpr (power_nz D.exp z)
  have ht := norm_pos_iff.mpr (P.nz hz)
  have hr := zero_lt_one.trans_le (P.big hz)
  have hb : 12*k*C/P.R z ≤ 48*k*C/‖z‖ := by
    rw [div_le_div_iff₀ hr ht]
    linarith only [mul_le_mul_of_nonneg_left hz.2.le (show 0 ≤ k*C by positivity)]
  rw [F.unit_error _ (P.nz hz),norm_div,div_le_iff₀ hp]
  have := D.weight_pos k (P.R z)
  have := Real.exp_pos (8*k*(a+1)^2+a + 10*k*(D.size+n))
  have := show 0 < D.reserve k a n from this
  have := show 0 < growth s n z from Real.exp_pos _
  calc
    _ ≤ 3*M*D.cost k (2*k*C) j (P.R z) := h.global hz j
    _ ≤ 3*M*(D.weight k (P.R z)*(Real.exp D.size*(3*(2*k*C))^j*j.factorial)*(2/P.R z)^j) := by
      unfold Profile.cost
      gcongr; exact D.budget_factorial (by positivity) j
    _ = 3*M*(D.weight k (P.R z)*Real.exp D.size)*(12*k*C/P.R z)^j*j.factorial := by
      rw [show 12*k*C/P.R z=3*(2*k*C)*(2/P.R z) by ring,mul_pow (3*(2*k*C))]; ring
    _ ≤ 3*M*(‖power D.exp z‖*D.reserve k a n*growth s n z)*(48*k*C/‖z‖)^j*j.factorial := by gcongr
    _ = _ := by unfold major; ring

end Valid
end Hilbert16.Transfer.Sector


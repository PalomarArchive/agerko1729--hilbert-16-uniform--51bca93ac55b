module

public import Hilbert16.Transfer.Root.Budget
public import Hilbert16.Transfer.Root.Transport

@[expose] public section

/-! Norms of normalized powers on the physical contour.
High-degree positive powers require a cutoff proportional
to the outer radius. -/

noncomputable section
namespace Hilbert16.Transfer.Sector.Root
open Set Filter Topology Function
variable {I Y : Type} {q Q z w : ℂ} {M b r s t x : ℝ} {σ : Bool}

open Law
namespace Site
variable (A : Site I) (p : Twig I) {v : Twig I} {i : I}

variable {C k : ℝ} {j : Pitch}

structure Range (C : ℝ) (w : ℂ) : Prop where
  one : 1 ≤ C
  side : w ∈ A.P.region
  nz : A.q ≠ 0
  pos : 0 < ‖A.Q‖
  left : ‖A.q‖ ≤ C*‖w‖
  right : ‖w‖ ≤ C*‖A.Q‖

variable {A} (h : A.Range C w)
include h

theorem Range.weight (hk : k*(A.L.shape j).high ≤ 200*‖A.Q‖) :
    ‖A.L.base A.q A.Q j‖*(A.L.shape j).weight k (A.P.R w) ≤ Real.exp (1000*C*(j.1+j.2)) := by
  let D := A.L.shape j
  let r := A.P.R w
  have hp := norm_pos_iff.mpr h.nz
  have hq := h.pos
  have hc := h.one
  have hr := zero_lt_one.trans_le (A.P.big h.side)
  have hd := D.shift_pos k hr
  have ht : Real.log (2/r) + Real.log ‖A.q‖ ≤ 1000*C := by
    rw [← Real.log_mul (by positivity) hp.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [sub_le_iff_le_add,div_mul_eq_mul_div,div_le_iff₀ hr]
    have hz := mul_le_mul_of_nonneg_left h.side.2.le (zero_le_one.trans hc)
    linarith [h.left,mul_nonneg (zero_le_one.trans hc) hr.le]
  have hu : Real.log (4*D.shift k r)-Real.log ‖A.Q‖ ≤ 1000*C := by
    rw [← Real.log_div (by positivity) hq.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [sub_le_iff_le_add,div_le_iff₀ hq]
    have hv : D.shift k r ≤ 200*C*‖A.Q‖ := by
      apply max_le
      · linarith [A.P.sizeR w,h.right,mul_nonneg (zero_le_one.trans hc) hq.le]
      exact hk.trans (mul_le_mul_of_nonneg_right (by linarith) hq.le)
    linarith [mul_nonneg (zero_le_one.trans hc) hq.le]
  have hm := add_le_add (mul_le_mul_of_nonneg_left hu D.hpos) (mul_le_mul_of_nonneg_left ht D.lpos)
  have hh : D.high+D.low ≤ (j.1:ℝ)+j.2 := by
    change A.L.s*j.1+A.L.s*j.2 ≤ _
    rw [← mul_add]
    exact mul_le_of_le_one_left (by positivity) A.L.small
  change ‖power D.low A.q / power D.high A.Q‖*D.weight k r ≤ _
  rw [norm_div,power_norm,power_norm,Profile.weight,Profile.heat,show D.fast=0 from rfl,
    ← Real.exp_sub,← Real.exp_add,Real.exp_le_exp]
  linarith only [hm,mul_le_mul_of_nonneg_right hh (zero_le_one.trans hc)]

lemma Range.control (hm : (j.1:ℝ) ≤ 2*‖A.Q‖) :
    ‖A.L.base A.q A.Q j‖*(A.L.shape j).weight 96 (A.P.R w) ≤ Real.exp (1000*C*(j.1+j.2)) := by
  apply h.weight
  have ht : (A.L.shape j).high ≤ j.1 := mul_le_of_le_one_left (Nat.cast_nonneg _) A.L.small
  linarith [h.pos]

lemma Range.part (i : I) :
    ‖A.part i w‖ ≤ ‖A.g i‖*Real.exp (1000*C*((A.L.pitch i).1+(A.L.pitch i).2)) := by
  rw [Site.part,a,norm_mul,norm_mul,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_left ((A.L.shape _).power_le 0 h.side) (norm_nonneg _)).trans
    (h.weight (by simp))

lemma Range.envelope {K : Kernel} (p : Twig I) (hK : A.L.Guard A.side A.b (A.L.level p) K M)
    (hm : ((A.L.level p).1:ℝ) ≤ 2*‖A.Q‖) :
    ‖A.u p * K.funOf w‖ ≤ ‖amp A.g A.δ p‖*M*Real.exp (1000*C*A.L.extent p) := by
  rw [u,norm_mul,norm_mul]
  have ht : ((A.L.level p).1:ℝ)+(A.L.level p).2 ≤ A.L.extent p := by exact_mod_cast (A.L.size_est p).2.2
  have hd := h.control hm
  have hc := h.one
  have hh := hK.nonneg
  refine (mul_le_mul_of_nonneg_left (hK.bound w h.side) (by positivity)).trans ?_
  rw [mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left (hd.trans (by gcongr)) (by positivity)

end Site
end Hilbert16.Transfer.Sector.Root


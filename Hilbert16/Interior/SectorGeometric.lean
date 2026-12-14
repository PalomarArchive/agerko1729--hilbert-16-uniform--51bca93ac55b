module

public import Hilbert16.Interior.SectorSalient
public import Hilbert16.Transfer.Layer.Sums

@[expose] public section

/-! # Geometric charges, their omitted tails, and frozen cutoffs -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Transfer.Sector
open Gevrey
variable {g : ℕ → ℂ} {B u : ℝ} {m n : ℕ}

def decay (n : ℕ) := (1/2:ℝ)^n
theorem sums_decay : HasSum decay 2 := by
  have h := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  norm_num at h
  exact h

theorem decay_exp (m : ℕ) : decay m ≤ Real.exp (-(m:ℝ)/2) := by
  rw [show -(m:ℝ)/2 = m*(-(1/2:ℝ)) by ring,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (-(1/2:ℝ))]) _

def prices (k n : ℕ) := (1+(n:ℝ))^k * decay n
theorem prices_sum (k : ℕ) : Summable (prices k) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one k (by norm_num : ‖(1/2:ℝ)‖ < 1)
  have hh := ((summable_nat_add_iff 1).mpr h).mul_left 2
  refine hh.congr fun n => ?_
  simp only [prices,decay,pow_succ,Nat.cast_add,Nat.cast_one,add_comm (n:ℝ) 1]
  ring

theorem geom_tail (hm : m ≤ n) (hb : 0 ≤ B)
    (h : ∀ j, m ≤ j → j < n → ‖g j‖ ≤ B*decay j) :
    ‖sum g n-sum g m‖ ≤ 2*B*decay m := by
  have hp (k) (hk : m ≤ k) (hl : k ≤ n) : ‖sum g k-sum g m‖ ≤ 2*B*decay m-2*B*decay k := by
    induction k,hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have he : decay (k+1) = decay k/2 := by simp [decay,pow_succ,div_eq_mul_inv]
      rw [sum_succ,add_sub_right_comm,he]
      linarith [norm_add_le (sum g k-sum g m) (g k),h k hk hl,ih (by omega)]
  exact (hp n hm le_rfl).trans (sub_le_self _ (by unfold decay; positivity))

theorem enabled_decay (h : ∀ j : ℕ,(j:ℝ) < u → ‖g j‖ ≤ B*decay j) (hb : 0 ≤ B) (j : ℕ) :
    ‖enabled u g j‖ ≤ B*decay j := by
  rcases lt_or_ge (j:ℝ) u with hj|hj
  · exact (enabled_bound _ _ _).trans (h j hj)
  rw [enabled,gate_zero hj,zero_mul,norm_zero]
  unfold decay; positivity

theorem geom_cut (h : ∀ j : ℕ,(j:ℝ) < u → ‖g j‖ ≤ B*decay j) (hb : 0 ≤ B) :
    ‖truncate u g‖ ≤ 2*B := by
  simpa [truncate,sum_zero,decay] using geom_tail (Nat.zero_le ⌈u⌉₊) hb (fun j _ _ => enabled_decay h hb j)

theorem geom_error (h : ∀ j,‖g j‖ ≤ B*decay j) (hb : 0 ≤ B) (hu : (m:ℝ) ≤ u) :
    ‖truncate u g - ∑' j,g j‖ ≤ 4*B*decay m := by
  have ha : Summable g := (sums_decay.summable.mul_left B).of_norm_bounded h
  have he : ‖(∑' j,g j)-sum g m‖ ≤ 2*B*decay m := by
    exact le_of_tendsto (ha.hasSum.tendsto_sum_nat.sub_const _).norm
      ((eventually_ge_atTop m).mono fun n hn => geom_tail hn hb (fun j _ _ => h j))
  have ht : ‖truncate u g - sum g m‖ ≤ 2*B*decay m := by
    rw [truncate,← prefix_eq (a:=g) hu]
    exact geom_tail (Nat.cast_le.mp (hu.trans (Nat.le_ceil u))) hb (fun j _ _ => (enabled_bound _ _ _).trans (h j))
  have hk := dist_triangle (truncate u g) (sum g m) (∑' j,g j)
  rw [dist_comm (sum g m),dist_eq_norm,dist_eq_norm,dist_eq_norm] at hk
  linarith

end Hilbert16.Transfer.Sector


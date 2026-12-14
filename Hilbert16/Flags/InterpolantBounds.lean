module

public import Hilbert16.Flags.Interpolant

@[expose] public section

/-! Uniform strip bounds and the ordinary margin for Gaussian test paths. -/

noncomputable section
open Filter Function Set Complex Topology Metric
namespace Hilbert16.Flags.Gaussian

theorem vertical_bound (n : ℕ) (T : ℝ) : ∃ M ≥ 0, ∀ (u c : ℝ) (z : ℂ),
    |c| * |z.im| ≤ T → ‖mono 0 n u c z - mono 0 n u c z.re‖ ≤ |c| * |z.im| * M := by
  obtain ⟨M,hM,hm⟩ := bound_mono 1 n T
  refine ⟨M,hM,fun u c z h => ?_⟩
  have he : ‖z - (z.re:ℂ)‖ = |z.im| := by
    rw [show z - (z.re:ℂ) = z.im * I from sub_eq_iff_eq_add'.mpr (re_add_im z).symm]
    simp
  have hb : ∀ w ∈ closedBall (z.re:ℂ) |z.im|, ‖_root_.deriv (mono 0 n u c) w‖ ≤ |c| * M := by
    intro w hw
    have hi : |w.im| ≤ |z.im| := by
      have hx := (abs_im_le_norm (w-(z.re:ℂ))).trans (by simpa [mem_closedBall,dist_eq_norm] using hw)
      simpa using hx
    rw [(deriv_mono 0 n u c w).deriv]
    simpa using hm u c w ((mul_le_mul_of_nonneg_left hi (abs_nonneg _)).trans h)
  have hh := (convex_closedBall (z.re:ℂ) |z.im|).norm_image_sub_le_of_norm_deriv_le
    (fun w _ => (analytic_mono 0 n u c w).differentiableAt) hb
    (mem_closedBall_self (abs_nonneg _)) (show z ∈ closedBall (z.re:ℂ) |z.im| by simp [dist_eq_norm,he])
  rwa [he,mul_right_comm] at hh

namespace Data
variable {m : ℕ}

def cost (D : Data m) := ‖D.jets‖ / D.jetRate + |D.offset| * (D.valueRate / D.jetRate)

theorem series_bound (m k : ℕ) (T : ℝ) : ∃ M ≥ 0, ∀ (D : Data m) (z : ℂ),
    1 ≤ D.jetRate → D.valueRate ∈ Icc 0 D.jetRate → D.jetRate * |z.im| ≤ T →
    ‖D.series k z‖ ≤ D.cost * D.jetRate^k * M := by
  choose N hN hn using fun i : Fin m => bound_mono k (i.val+1) T
  obtain ⟨C,hC,hc⟩ := coeff_bound m
  refine ⟨C * ∑ i, N i,mul_nonneg hC (Finset.sum_nonneg fun _ _ => hN _),fun D z hj hd hz => ?_⟩
  have hp := zero_le_one.trans hj
  have ha : ‖D.a‖ ≤ C * D.cost := hc _ _ _ hj hd D.jets
  calc
    _ ≤ ∑ i, ‖(D.a i:ℂ) * mono k (i.val+1) D.center D.jetRate z‖ := norm_sum_le _ _
    _ ≤ ∑ i, (C * D.cost) * (D.jetRate^k * N i) := Finset.sum_le_sum fun i _ => by
      have hh := hn i D.center D.jetRate z
      rw [abs_of_nonneg hp] at hh
      rw [norm_mul,norm_real]
      exact mul_le_mul ((norm_le_pi_norm _ i).trans ha) (hh hz) (norm_nonneg _) ((norm_nonneg _).trans ha)
    _ = _ := by rw [← Finset.mul_sum,← Finset.mul_sum]; ring

theorem cost_nonneg {D : Data m} (hc : 1 ≤ D.jetRate) (hd : 0 ≤ D.valueRate) : 0 ≤ D.cost := by
  unfold cost
  positivity

theorem jet_bound (m k : ℕ) (T : ℝ) : ∃ M ≥ 0, ∀ (D : Data m) (z : ℂ),
    1 ≤ D.jetRate → D.valueRate ∈ Icc 0 D.jetRate → D.jetRate * |z.im| ≤ T →
    ‖D.path k z - D.base k‖ ≤ (|D.offset| * D.valueRate^k + D.cost * D.jetRate^k) * M := by
  obtain ⟨M,hM,hm⟩ := bound_mono k 0 T
  obtain ⟨N,hN,hn⟩ := series_bound m k T
  refine ⟨max M N,hM.trans (le_max_left _ _),fun D z hc hd hz => ?_⟩
  have hb := hm D.center D.valueRate z
  rw [abs_of_nonneg hd.1] at hb
  have he := hb ((mul_le_mul_of_nonneg_right hd.2 (abs_nonneg _)).trans hz)
  rw [path,add_assoc,add_sub_cancel_left,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,norm_real,Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left (le_max_left _ _)
      (pow_nonneg hd.1 _))) (abs_nonneg _)
  exact (hn D z hc hd hz).trans (mul_le_mul_of_nonneg_left (le_max_right _ _)
    (mul_nonneg (cost_nonneg hc hd.1) (pow_nonneg (zero_le_one.trans hc) _)))

theorem margin (m : ℕ) : ∃ M ≥ 0, ∀ (D : Data m) (z : ℂ),
    1 ≤ D.jetRate → D.valueRate ∈ Icc 0 D.jetRate → D.jetRate * |z.im| ≤ 1 →
    ∃ t ∈ Icc (0:ℝ) 1, ‖D.path 0 z - ↑(D.limit + D.offset*t)‖ ≤ D.cost * M := by
  obtain ⟨M,hM,hm⟩ := vertical_bound 0 1
  obtain ⟨N,hN,hn⟩ := series_bound m 0 1
  refine ⟨M+N,add_nonneg hM hN,fun D z hc hd hz => ?_⟩
  let t := Real.exp (-(D.valueRate*(z.re-D.center))^2)
  have ht : mono 0 0 D.center D.valueRate z.re = t := by simp [mono,jet,kernel,t]
  refine ⟨t,⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))⟩,?_⟩
  have he : D.path 0 z - ↑(D.limit + D.offset*t) =
      D.offset * (mono 0 0 D.center D.valueRate z - mono 0 0 D.center D.valueRate z.re) + D.series 0 z := by
    simp only [ht,path,base,ite_true,ofReal_add,ofReal_mul]
    ring
  rw [he,mul_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ (by simpa using hn D z hc hd hz))
  have hb := hm D.center D.valueRate z
  rw [abs_of_nonneg hd.1] at hb
  have hv : D.valueRate * |z.im| ≤ D.valueRate / D.jetRate := by
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ hd.1
    rw [← one_div,le_div_iff₀ (zero_lt_one.trans_le hc),mul_comm]
    exact hz
  rw [norm_mul,norm_real,Real.norm_eq_abs]
  calc
    _ ≤ |D.offset| * (D.valueRate * |z.im| * M) :=
      mul_le_mul_of_nonneg_left (hb ((mul_le_mul_of_nonneg_right hd.2 (abs_nonneg _)).trans hz)) (abs_nonneg _)
    _ ≤ |D.offset| * (D.valueRate / D.jetRate) * M := by rw [← mul_assoc]; gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (div_nonneg (norm_nonneg _)
      (zero_le_one.trans hc))) hM

end Data
end Hilbert16.Flags.Gaussian

module

public import Hilbert16.Interior.SceneVariation

@[expose] public section

/-!
# A small primitive controlling the physical integral of fast profiles

The signed sum uses the nonzero limiting logarithmic
velocities. The absolute value is taken on the ordinary
coefficient, so an identically zero profile causes no
differentiability issue.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Diagonal Dulac

variable {α : Type} {U : Generic α} {n : ℕ} {f : Fin n → Point α → ℝ} {x : Point α}

theorem smooth_sum (h : ∀ i, Smooth (f i) x) (v : Plane) :
    Smooth (fun x => ∑ i, f i x) x ∧ speed (fun x => ∑ i, f i x) x v = ∑ i, speed (f i) x v := by
  have hh : Smooth (fun x => ∑ i, f i x) x := DifferentiableAt.fun_sum fun i _ => h i
  exact ⟨hh,speed_of_path hh (HasDerivAt.fun_sum fun i _ => (h i).deriv v)⟩

variable {Q : Type} (r β : Fin n → ℚ) (a : α → Space Q n) (t z : Point α → ℝ)

def fast (x : Point α) := (joint r β (a x.1) (t x) (z x)).2

theorem absolute_deriv (i : Fin n) (ht : Smooth t x) (hz : Smooth z x) (v : Plane) :
    let y := fun x => |fast r β a t z x i|
    Smooth y x ∧ speed y x v = y x*((r i:ℝ)*speed t x v + (β i:ℝ)*speed z x v) := by
  let y := fun u : Point α => |(a u.1).2 i| * Real.exp ((r i:ℝ)*t u + (β i:ℝ)*z u)
  have he : (fun x => |fast r β a t z x i|) = y := by ext; simp [fast,joint,abs_mul,y]
  rw [he]
  have h : Smooth y x :=
    ((ht.const_mul (r i:ℝ)).add (hz.const_mul (β i:ℝ))).exp.const_mul |(a x.1).2 i|
  refine ⟨h,speed_of_path h ?_⟩
  have hh := (((ht.deriv v).const_mul (r i:ℝ)).add ((hz.deriv v).const_mul (β i:ℝ))).exp.const_mul |(a x.1).2 i|
  exact hh.congr_deriv (by simp [path_zero,mul_assoc,y])

theorem fast_primitive {w : Point α → Plane} {u : Point α → ℝ}
    (hl : Tendsto (fast r β a t z) U.tested (𝓝 0))
    (hs : ∀ᶠ x in U.tested, Smooth t x ∧ Smooth z x ∧ 0 < u x)
    (hv : ∀ i, ∃ l : ℝ, l ≠ 0 ∧ Tendsto
      (fun x => ((r i:ℝ)*speed t x (w x)+(β i:ℝ)*speed z x (w x))/u x) U.tested (𝓝 l))
    (C : ℝ) :
    ∃ g : Point α → ℝ, Tendsto g U.tested (𝓝 0) ∧ ∀ᶠ x in U.tested,
      Smooth g x ∧ C*‖fast r β a t z x‖*u x ≤ speed g x (w x) := by
  choose l hn hm using hv
  let M := |C|+1
  have hM : 0 < M := by unfold M; positivity
  let c := fun i => (M+1)/l i
  let y := fast r β a t z
  let H := fun i x => c i*|y x i|
  have h₀ (i) : Tendsto (H i) U.tested (𝓝 0) := by
    simpa only [Pi.zero_apply,abs_zero,mul_zero] using ((tendsto_pi_nhds.mp hl i).abs.const_mul (c i))
  have h₁ (i) : ∀ᶠ x in U.tested, Smooth (H i) x ∧ |y x i| *(M*u x) ≤ speed (H i) x (w x) := by
    have he : M < c i*l i := by simp [c,hn i]
    filter_upwards [hs,((hm i).const_mul (c i)).eventually_const_lt he] with x hs hv
    obtain ⟨ha,hb⟩ := absolute_deriv r β a t z i hs.1 hs.2.1 (w x)
    have h : Smooth (H i) x := ha.const_mul (c i)
    have hh : speed (H i) x (w x) = c i*speed (fun x => |y x i|) x (w x) :=
      speed_of_path h ((ha.deriv _).const_mul (c i))
    rw [← mul_div_assoc,lt_div_iff₀ hs.2.2] at hv
    refine ⟨h,?_⟩
    rw [hh,hb,mul_left_comm (c i)]
    exact mul_le_mul_of_nonneg_left hv.le (abs_nonneg _)
  let g := fun x => ∑ i, H i x
  have hg : Tendsto g U.tested (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => h₀ i)
  refine ⟨g,hg,?_⟩
  filter_upwards [hs,eventually_all.mpr h₁] with x hs h
  obtain ⟨ha,hb⟩ := smooth_sum (fun i => (h i).1) (w x)
  refine ⟨ha,?_⟩
  have ht : ‖y x‖ ≤ ∑ i, |y x i| := by
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _))).mpr fun i => ?_
    exact Finset.single_le_sum (f := fun i => |y x i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  calc
    _ ≤ M*‖y x‖*u x := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _)) hs.2.2.le
    _ = ‖y x‖*(M*u x) := by ring
    _ ≤ (∑ i, |y x i|)*(M*u x) := mul_le_mul_of_nonneg_right ht (mul_pos hM hs.2.2).le
    _ ≤ _ := by rw [Finset.sum_mul,hb]; exact Finset.sum_le_sum fun i _ => (h i).2

end Hilbert16.Interior.Scene

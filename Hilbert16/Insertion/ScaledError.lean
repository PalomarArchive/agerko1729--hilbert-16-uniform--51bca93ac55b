module

public import Hilbert16.Insertion.HorizontalSlope
public import Hilbert16.Elimination.Slice

@[expose] public section

/-! A power error at the moving width, with room to divide by any
smaller prescribed power. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion
variable {ι : Type*} {l : Filter ι} {r w e : ι → ℝ} {C : ℝ} {k n : ℕ}

theorem scaled_error (h : ∀ᶠ i in l, |e i| ≤ C * |r i|^n) (hn : k < n)
    (hr : Tendsto r l (𝓝 0)) (hu : ∀ᶠ i in l, r i ≠ 0) :
    Tendsto (fun i => e i / r i^k) l (𝓝 0) := by
  have ht : Tendsto (fun i => C * |r i|^(n-k)) l (𝓝 0) := by
    simpa only [abs_zero,zero_pow (by omega : n-k ≠ 0),mul_zero] using (hr.abs.pow (n-k)).const_mul C
  apply squeeze_zero_norm' _ ht
  filter_upwards [h,hu] with i hi hu
  rw [Real.norm_eq_abs,abs_div,abs_pow,div_le_iff₀ (pow_pos (abs_pos.mpr hu) _),mul_assoc,← pow_add,
    Nat.sub_add_cancel hn.le]
  exact hi

theorem scaled_width (h : ∀ᶠ i in l, |w i - r i| ≤ |r i|^2)
    (hr : Tendsto r l (𝓝 0)) (hu : ∀ᶠ i in l, r i ≠ 0) :
    Tendsto (fun i => w i / r i) l (𝓝 1) := by
  have he : ∀ᶠ i in l, |w i - r i| ≤ 1 * |r i|^2 := by simpa only [one_mul] using h
  have ht := (scaled_error he (by decide : 1 < 2) hr hu).add_const 1
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [hu] with i hi
  rw [pow_one,sub_div,div_self hi,sub_add_cancel]

theorem scaled_mass {f g : ι → ℝ} {v : ℝ} (hr : ∀ᶠ i in l, r i ≠ 0)
    (hw : Tendsto (fun i => w i/r i) l (𝓝 1))
    (hf : Tendsto (fun i => f i/r i^k) l (𝓝 v))
    (he : Tendsto (fun i => (g i-f i)/r i^k) l (𝓝 0)) :
    Tendsto (fun i => g i/w i^k) l (𝓝 v) := by
  have ht := (he.add hf).div (hw.pow k) (by simp)
  rw [zero_add,one_pow,div_one] at ht
  refine ht.congr' ?_
  filter_upwards [hr] with i hi
  simp only [Pi.div_apply,← add_div,sub_add_cancel,div_pow,div_div_div_cancel_right₀ (pow_ne_zero _ hi)]

end Hilbert16.Insertion

module

public import Hilbert16.Insertion.SharpWeight

@[expose] public section

/-! An error of strictly higher order preserves the leading rate
and the order of the reciprocal. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Implicit Reexpansion
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ι : Type*} {l : Filter ι} {x : ι → V} {U : ι → ℝ} {f g : V → ℝ} {k : ℕ} {a b : ℝ}

variable {u v : ι → ℝ}

theorem rate_zero {E : Type*} [NormedAddCommGroup E] {u : ι → E}
    (h : Rate l U a u) (ht : Tendsto U l atTop) (ha : 0 < a) : Tendsto u l (𝓝 0) :=
  squeeze_zero_norm' (h (a/2) (half_lt_self ha))
    (Real.tendsto_exp_atBot.comp (ht.const_mul_atTop_of_neg (neg_neg_of_pos (half_pos ha))))

theorem sharp_ratio (hu : Sharp l U a u) (ht : Tendsto U l atTop) (ha : a < b)
    (hv : Rate l U b (fun i => u i-v i)) : Tendsto (fun i => v i / u i) l (𝓝 1) := by
  have he := hv.product hu.inverse (v := fun i => (u i - v i) * (u i)⁻¹)
    (Eventually.of_forall fun _ => (norm_mul _ _).le)
  have hf := (rate_zero he ht (by linarith)).const_sub 1
  rw [sub_zero] at hf
  refine hf.congr' ?_
  filter_upwards [hu.nonzero] with i hi
  rw [sub_mul,mul_inv_cancel₀ hi,sub_sub_cancel,div_eq_mul_inv]

theorem Sharp.ratio {c : ℝ} (hu : Sharp l U a u) (ht : Tendsto U l atTop) (hc : c ≠ 0)
    (hr : Tendsto (fun i => v i / u i) l (𝓝 c)) : Sharp l U a v := by
  have hf := Rate.bounded ht (hr.norm.eventually (eventually_le_nhds (lt_add_one _)))
  have hg := Rate.bounded ht ((hr.inv₀ hc).norm.eventually (eventually_le_nhds (lt_add_one _)))
  have he := hr.eventually_ne hc
  refine ⟨he.mono fun _ h => (div_ne_zero_iff.mp h).1,?_,?_⟩
  · rw [← zero_add a]
    refine hf.product hu.rate ?_
    filter_upwards [he] with i hi
    rw [← norm_mul,div_mul_cancel₀ _ (div_ne_zero_iff.mp hi).2]
  rw [← zero_add (-a)]
  refine hg.product hu.inverse ?_
  filter_upwards [he] with i hi
  change ‖(v i)⁻¹‖ ≤ ‖(v i/u i)⁻¹‖ * ‖(u i)⁻¹‖
  rw [← norm_mul,← mul_inv,div_mul_cancel₀ _ (div_ne_zero_iff.mp hi).2]

theorem floor_rate {E : Type*} [NormedAddCommGroup E] {u : ι → E} {D : Floor l} (q : ℕ)
    {c : ℝ} (h : ∀ᶠ i in l, ‖u i‖ ≤ c * D.r i^q) : Rate l (clock D) q u := by
  have hr : Rate l (clock D) q (fun i => D.r i^q) := by
    intro d hd
    filter_upwards [weight D q,(time D).eventually_ge_atTop 0] with i hi ht
    rw [← hi,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right (neg_le_neg hd.le) ht
  rw [← zero_add (q:ℝ)]
  refine (Rate.const (time D) c).product hr ?_
  filter_upwards [h,D.pos] with i hi hp
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (pow_pos hp _)]
  exact hi.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))

end Hilbert16.Insertion

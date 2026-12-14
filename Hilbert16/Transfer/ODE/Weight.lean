module

public import Hilbert16.Transfer.ODE.Line

@[expose] public section

/-! Exponentially weighted uniform norm for an undamped Volterra equation. -/

noncomputable section

namespace Hilbert16.Transfer.ODE

open Set Filter Topology MeasureTheory

structure Weight where
  w : ℝ → ℝ
  cost : ℝ → ℝ
  max : ℝ
  cts : Continuous w
  cont : Continuous cost
  deriv : ∀ t, HasDerivAt w (2*cost t*w t) t
  nonneg : ∀ t : Time, 0 ≤ cost t
  lower : ∀ t : Time, 1 ≤ w t
  upper : ∀ t : Time, w t ≤ max

namespace Weight

variable (H : Weight) {u v : Arc} {t : Time}

lemma pos (t : Time) : 0 < H.w t := zero_lt_one.trans_le (H.lower t)
lemma max_pos : 0 < H.max := (H.pos left).trans_le (H.upper left)

def large : Arc := ⟨fun t => H.w t,Complex.continuous_ofReal.comp (H.cts.comp continuous_subtype_val)⟩
def small : Arc := ⟨fun t => (H.w t : ℂ)⁻¹,H.large.continuous.inv₀ (fun t => Complex.ofReal_ne_zero.mpr (H.pos t).ne')⟩
def up (u : Arc) := H.large * u
def down (u : Arc) := H.small * u

@[simp] lemma up_sub (u v : Arc) : H.up (u-v) = H.up u-H.up v := mul_sub _ _ _
@[simp] lemma down_sub (u v : Arc) : H.down (u-v) = H.down u-H.down v := mul_sub _ _ _
@[simp] lemma up_zero : H.up 0 = 0 := mul_zero _
@[simp] lemma down_zero : H.down 0 = 0 := mul_zero _

@[simp] lemma up_down (u : Arc) : H.up (H.down u) = u := ContinuousMap.ext fun t =>
  mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (H.pos t).ne') (u t)

@[simp] lemma down_up (u : Arc) : H.down (H.up u) = u := ContinuousMap.ext fun t =>
  inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (H.pos t).ne') (u t)

lemma up_hol (u : Arc) : AnalyticAt ℂ H.up u := analyticAt_const.mul analyticAt_id
lemma down_hol (u : Arc) : AnalyticAt ℂ H.down u := analyticAt_const.mul analyticAt_id

lemma up_val (u : Arc) (t : Time) : ‖H.up u t‖ = H.w t*‖u t‖ := by
  change ‖(H.w t:ℂ)*u t‖ = _
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (H.pos t).le]

lemma down_val (u : Arc) (t : Time) : ‖H.down u t‖ = ‖u t‖/H.w t := by
  change ‖(H.w t:ℂ)⁻¹*u t‖ = _
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (H.pos t).le,div_eq_inv_mul]

lemma up_bound (u : Arc) : ‖H.up u‖ ≤ H.max*‖u‖ := by
  rw [ContinuousMap.norm_le _ (mul_nonneg H.max_pos.le (norm_nonneg _))]
  intro t
  rw [H.up_val]
  exact mul_le_mul (H.upper t) (u.norm_coe_le_norm t) (norm_nonneg _) H.max_pos.le

lemma down_bound (u : Arc) : ‖H.down u‖ ≤ ‖u‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg _)]
  intro t
  rw [H.down_val]
  exact (div_le_self (norm_nonneg _) (H.lower t)).trans (u.norm_coe_le_norm t)

theorem half (h : ∀ t : Time, ‖u t‖ ≤ H.cost t * ‖v t‖) :
    ‖H.down (primitive u)‖ ≤ ‖H.down v‖/2 := by
  let C := ‖H.down v‖/2
  let g := fun t => (2*H.cost t*H.w t)*C
  have hc : 0 ≤ C := by unfold C; positivity
  have hg : Continuous g := ((continuous_const.mul H.cont).mul H.cts).mul continuous_const
  have he (t : Time) : ‖u t‖ ≤ g t := by
    have ht := (H.down v).norm_coe_le_norm t
    rw [H.down_val,div_le_iff₀ (H.pos t)] at ht
    exact ((h t).trans (mul_le_mul_of_nonneg_left ht (H.nonneg t))).trans_eq (by unfold g C; ring)
  refine (ContinuousMap.norm_le _ hc).mpr fun t => ?_
  rw [H.down_val,div_le_iff₀ (H.pos t)]
  have ht : ∀ s ∈ Ioc (0:ℝ) t, ‖run u s‖ ≤ g s := by
    intro s hs
    let a : Time := ⟨s,hs.1.le,hs.2.trans t.2.2⟩
    change ‖run u a‖ ≤ g a
    rw [run_eq]
    exact he a
  refine (intervalIntegral.norm_integral_le_of_norm_le t.2.1 (Eventually.of_forall ht)
    (hg.intervalIntegrable _ _)).trans ?_
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := g) (a := 0) (b := (t:ℝ))
    (fun s _ => (H.deriv s).mul_const C) (hg.intervalIntegrable _ _)
  rw [hi]
  exact (sub_le_self _ (mul_nonneg (H.pos left).le hc)).trans_eq (mul_comm _ _)

end Weight
end Hilbert16.Transfer.ODE


module

public import Hilbert16.Interior.Endpoint

@[expose] public section

/-! # Endpoint layers with an unbounded clock (equation 13.1) -/

namespace Hilbert16.Interior

open Dulac Set Filter Function
open scoped Topology

noncomputable section

def side (e : Bool) (t : ℝ) := if e then t else 1-t

def layer (e : Bool) (r L t : ℝ) := Real.exp (-(r*L)*side e t)

theorem layer_positive (e : Bool) (r L t : ℝ) : 0 < layer e r L t := Real.exp_pos _

theorem layer_le_one (e : Bool) {r L t : ℝ} (hr : 0 ≤ r) (hL : 0 ≤ L) (ht : t ∈ Time) :
    layer e r L t ≤ 1 := by
  have hs : 0 ≤ side e t := by cases e <;> simp [side,ht.1,ht.2]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hr hL)) hs)

theorem analytic_layer {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
    (e : Bool) (r : ℝ) {L t : X → ℝ} (hL : AnalyticAt ℝ L x) (ht : AnalyticAt ℝ t x) :
    AnalyticAt ℝ (fun y => layer e r (L y) (t y)) x := by
  have hs : AnalyticAt ℝ (fun y => side e (t y)) x := by
    cases e
    · exact analyticAt_const.sub ht
    exact ht
  exact (((analyticAt_const.mul hL).neg).mul hs).rexp'

theorem layer_deriv (e : Bool) (r L t : ℝ) :
    HasDerivAt (layer e r L) ((if e then -(r*L) else r*L) * layer e r L t) t := by
  cases e
  · refine ((((hasDerivAt_id' t).const_sub 1).const_mul (-(r*L))).exp).congr_deriv ?_
    simp [layer,side,mul_comm]
  refine (((hasDerivAt_id' t).const_mul (-(r*L))).exp).congr_deriv ?_
  simp [layer,side,mul_comm]

def layerCost (e : Bool) (r L : ℝ) (hr : 0 < r) (hL : 0 ≤ L) : Cost where
  rate t := L * layer e r L t
  primitive t := (layer e r L t-layer e r L 0)/(if e then -r else r)
  zero := by simp
  positive _ _ := mul_nonneg hL (layer_positive ..).le
  ode t _ := by
    refine (((layer_deriv e r L t).sub_const _).div_const _).congr_deriv ?_
    cases e <;> simp <;> field_simp

theorem layer_value (e : Bool) (r L : ℝ) (hr : 0 < r) (hL : 0 ≤ L) :
    (layerCost e r L hr hL).primitive 1 = (1-Real.exp (-(r*L)))/r := by
  cases e <;> simp [layerCost,layer,side]
  ring

theorem layer_bound (e : Bool) (r L : ℝ) (hr : 0 < r) (hL : 0 ≤ L) :
    (layerCost e r L hr hL).primitive 1 ≤ min L (1/r) := by
  rw [layer_value,le_min_iff]
  refine ⟨(div_le_iff₀ hr).mpr ?_,(div_le_div_iff_of_pos_right hr).mpr ?_⟩
  · linarith [Real.add_one_le_exp (-(r*L))]
  linarith [Real.exp_pos (-(r*L))]

def Cost.mul (A : Cost) (c : ℝ) (h : 0 ≤ c) : Cost where
  rate t := c*A.rate t
  primitive t := c*A.primitive t
  zero := by simp [A.zero]
  positive _ ht := mul_nonneg h (A.positive _ ht)
  ode _ ht := (A.ode _ ht).const_mul c

def Cost.add (A B : Cost) : Cost where
  rate t := A.rate t + B.rate t
  primitive t := A.primitive t + B.primitive t
  zero := by simp [A.zero,B.zero]
  positive _ ht := add_nonneg (A.positive _ ht) (B.positive _ ht)
  ode _ ht := (A.ode _ ht).add (B.ode _ ht)

def Cost.sum {n : ℕ} (A : Fin n → Cost) : Cost where
  rate t := ∑ i, (A i).rate t
  primitive t := ∑ i, (A i).primitive t
  zero := by simp [Cost.zero]
  positive _ ht := Finset.sum_nonneg fun i _ => (A i).positive _ ht
  ode _ ht := HasDerivAt.fun_sum fun i _ => (A i).ode _ ht

structure Profile (n : ℕ) where
  endAt : Fin n → Bool
  r : Fin n → ℝ
  positive : ∀ i, 0 < r i

namespace Profile
variable {n : ℕ} (E : Profile n) {L : ℝ} (a : Fin n → ℝ)

def val (L t : ℝ) (i : Fin n) := a i * layer (E.endAt i) (E.r i) L t

theorem abs_val_le (hL : 0 ≤ L) {t : ℝ} (ht : t ∈ Time) (i : Fin n) :
    |E.val a L t i| ≤ |a i| := by
  rw [val,abs_mul,abs_of_pos (layer_positive ..)]
  exact mul_le_of_le_one_right (abs_nonneg _) (layer_le_one _ (E.positive i).le hL ht)

theorem norm_val_le (hL : 0 ≤ L) {t : ℝ} (ht : t ∈ Time) : ‖E.val a L t‖ ≤ ‖a‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    (E.abs_val_le a hL ht i).trans (norm_le_pi_norm a i)

theorem analytic_val {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
    {f : X → Fin n → ℝ} {g t : X → ℝ} (hf : AnalyticAt ℝ f x)
    (hg : AnalyticAt ℝ g x) (ht : AnalyticAt ℝ t x) :
    AnalyticAt ℝ (fun y => E.val (f y) (g y) (t y)) x :=
  analyticAt_pi_iff.mpr fun i =>
    (analyticAt_pi_iff.mp hf i).mul (analytic_layer _ _ hg ht)

def cost (hL : 0 ≤ L) : Cost :=
  Cost.sum fun i => (layerCost (E.endAt i) (E.r i) L (E.positive i) hL).mul |a i| (abs_nonneg _)

def mass := ∑ i, |a i| / E.r i

theorem cost_bound (hL : 0 ≤ L) : (E.cost a hL).primitive 1 ≤ E.mass a := by
  unfold cost Cost.sum mass
  dsimp only
  refine Finset.sum_le_sum fun i _ => ?_
  change |a i| * (layerCost _ _ _ _ _).primitive 1 ≤ |a i| / E.r i
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left ((layer_bound _ _ _ _ _).trans (min_le_right _ _)) (abs_nonneg _)

theorem cost_rate (hL : 0 ≤ L) (t : ℝ) :
    (E.cost a hL).rate t = L * ∑ i, |E.val a L t i| := by
  rw [Finset.mul_sum]
  unfold cost Cost.sum
  dsimp only
  refine Finset.sum_congr rfl fun i _ => ?_
  change |a i| * (L * layer _ _ _ _) = _
  rw [val,abs_mul,abs_of_pos (layer_positive ..),mul_left_comm]

theorem cost_controls (hL : 0 ≤ L) (t : ℝ) : L * ‖E.val a L t‖ ≤ (E.cost a hL).rate t := by
  rw [cost_rate]
  apply mul_le_mul_of_nonneg_left _ hL
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).mpr fun i => ?_
  exact Finset.single_le_sum (f := fun i => |E.val a L t i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)

end Profile
end
end Hilbert16.Interior

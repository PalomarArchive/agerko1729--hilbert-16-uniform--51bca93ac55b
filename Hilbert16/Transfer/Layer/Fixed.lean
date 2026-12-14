module

public import Hilbert16.Transfer.Layer.Sums

@[expose] public section

/-! A holomorphic fixed point on any open domain where the
operator contracts for the supremum norm. -/

noncomputable section

namespace Hilbert16.Transfer.AnalyticSeries

open Set Filter Topology Metric
open scoped NNReal ENNReal
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

variable {S : Set E} {R : ℝ} {A : (E → ℂ) → (E → ℂ)} {f g : E → ℂ} {M : ℝ}

structure Bounded (S : Set E) (R : ℝ) (f : E → ℂ) : Prop where
  hol : AnalyticOnNhd ℂ f S
  norm : ∀ x ∈ S, ‖f x‖ ≤ R

lemma Bounded.sub (h : Bounded S R f) (k : Bounded S M g) : Bounded S (R+M) (f-g) :=
  ⟨fun _ hx => (h.hol _ hx).sub (k.hol _ hx),
   fun x hx => (norm_sub_le _ _).trans (add_le_add (h.norm x hx) (k.norm x hx))⟩

lemma Bounded.zero (hR : 0 ≤ R) : Bounded S R 0 :=
  ⟨fun _ _ => analyticAt_const,fun _ _ => by simpa using hR⟩

structure Contract (A : (E → ℂ) → (E → ℂ)) (S : Set E) (R : ℝ) : Prop where
  openS : IsOpen S
  nonneg : 0 ≤ R
  maps : ∀ {f}, Bounded S R f → Bounded S R (A f)
  lip : ∀ {f g M}, Bounded S R f → Bounded S R g → 0 ≤ M → Bounded S M (f-g) →
    Bounded S (M/2) (A f-A g)

def iterate (A : (E → ℂ) → (E → ℂ)) : ℕ → E → ℂ
  | 0 => 0
  | n+1 => A (iterate A n)

def delta (A : (E → ℂ) → (E → ℂ)) (n : ℕ) := iterate A (n+1)-iterate A n
def solution (A : (E → ℂ) → (E → ℂ)) (x : E) := ∑' n, delta A n x

namespace Contract
variable (h : Contract A S R)
include h

lemma bound (n) : Bounded S R (iterate A n) := by
  induction n with
  | zero => exact Bounded.zero h.nonneg
  | succ n ih => exact h.maps ih

lemma diff (n) : Bounded S (R*(1/2:ℝ)^n) (delta A n) := by
  induction n with
  | zero => simpa [delta,iterate] using h.bound 1
  | succ n ih =>
    rw [show R*(1/2:ℝ)^(n+1)=R*(1/2:ℝ)^n/2 by rw [pow_succ]; ring]
    exact h.lip (h.bound (n+1)) (h.bound n) (mul_nonneg h.nonneg (by positivity)) ih

lemma sums {x} (hx : x ∈ S) : HasSum (fun n => delta A n x) (solution A x) :=
  (((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left R).of_norm_bounded
    (fun n => (h.diff n).norm x hx)).hasSum

omit h [NormedAddCommGroup E] [NormedSpace ℂ E] in
lemma telescopes (x : E) (n : ℕ) : ∑ i ∈ Finset.range n, delta A i x = iterate A n x := by
  induction n with
  | zero => simp [iterate]
  | succ n ih => rw [Finset.sum_range_succ,ih,delta,Pi.sub_apply,add_sub_cancel]

lemma limit {x} (hx : x ∈ S) : Tendsto (fun n => iterate A n x) atTop (𝓝 (solution A x)) := by
  simpa only [telescopes] using (h.sums hx).tendsto_sum_nat

theorem good : Bounded S R (solution A) :=
  ⟨on_open h.openS ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left R)
    (fun n => (h.diff n).hol) (fun n => (h.diff n).norm),
   fun _ hx => le_of_tendsto (h.limit hx).norm (.of_forall fun n => (h.bound n).norm _ hx)⟩

lemma tail (n : ℕ) : Bounded S (2*R*(1/2:ℝ)^n) (solution A - iterate A n) := by
  refine ⟨(h.good.sub (h.bound n)).hol,fun x hx => ?_⟩
  have ht := (hasSum_nat_add_iff' n).mpr (h.sums hx)
  rw [telescopes] at ht
  have hr : HasSum (fun k : ℕ => (1/2:ℝ)^k) 2 := by
    convert hasSum_geometric_of_norm_lt_one (ξ := (1/2:ℝ)) (by norm_num) using 1
    norm_num
  exact (ht.norm_le_of_bounded (hr.mul_right (R*(1/2:ℝ)^n))
    (fun k => ((h.diff (k+n)).norm x hx).trans_eq (by rw [pow_add]; ring))).trans_eq (by ring)

theorem fixed : EqOn (A (solution A)) (solution A) S := by
  intro x hx
  have hr := h.nonneg
  have hi (n : ℕ) : ‖A (solution A) x-iterate A (n+1) x‖ ≤ (2*R*(1/2:ℝ)^n)/2 :=
    (h.lip h.good (h.bound n) (by positivity) (h.tail n)).norm x hx
  have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (2*R)
  have hq := le_of_tendsto_of_tendsto (tendsto_const_nhds.sub ((h.limit hx).comp (tendsto_add_atTop_nat 1))).norm
    (hp.div_const 2) (.of_forall hi)
  simpa [sub_eq_zero] using hq

end Contract
end Hilbert16.Transfer.AnalyticSeries


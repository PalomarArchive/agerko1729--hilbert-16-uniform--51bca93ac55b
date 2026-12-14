module

public import Hilbert16.Expansion.Decay

@[expose] public section

/-! Exponential comparison of a finite asymptotic expression on a filter. -/

noncomputable section
open Filter Function Topology
namespace Hilbert16.Expansion

variable {X : Type*} {l : Filter X} {V : X → ℝ} {F G : X → ℂ} {c d : ℝ}

lemma Estimate.sum {ι : Type*} {s : Finset ι} {g : ι → X → ℂ}
    (h : ∀ i ∈ s, Estimate l V (g i) c) : Estimate l V (∑ i ∈ s, g i) c := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨0,Eventually.of_forall fun _ => by simp [Real.exp_nonneg]⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self _ _)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

lemma Estimate.mono (h : Estimate l V G c) (hF : ∀ᶠ x in l, ‖F x‖ ≤ ‖G x‖) : Estimate l V F c :=
  let ⟨B,h⟩ := h
  ⟨B,hF.and h |>.mono fun _ hx => hx.1.trans hx.2⟩

lemma Estimate.of_bound {C : ℝ} (h : ∀ᶠ x in l, ‖F x‖ ≤ C) : Estimate l V F 0 :=
  ⟨C,h.mono fun x hx => hx.trans (by rw [zero_mul,sub_zero]; linarith [Real.add_one_le_exp C])⟩

lemma Estimate.of_subexponential (h : Subexponential l V F) (hc : c < 0) : Estimate l V F c := by
  simpa using h (-c) (neg_pos.mpr hc)

lemma Estimate.add_bound {H : X → ℂ} (h : Estimate l V F c) (k : Estimate l V G c)
    (hs : ∀ᶠ x in l, ‖H x‖ ≤ ‖F x‖ + ‖G x‖) : Estimate l V H c := by
  obtain ⟨A,h⟩ := h
  obtain ⟨B,k⟩ := k
  refine ⟨Real.log (Real.exp A + Real.exp B),?_⟩
  filter_upwards [hs,h,k] with x hs hx kx
  refine (hs.trans (add_le_add hx kx)).trans_eq ?_
  rw [Real.exp_sub,Real.exp_sub,Real.exp_sub,Real.exp_log (by positivity),add_div]

lemma Estimate.neg (h : Estimate l V F c) : Estimate l V (-F) c :=
  h.mono (Eventually.of_forall fun _ => by simp)

lemma Estimate.sub (h : Estimate l V F c) (k : Estimate l V G c) : Estimate l V (F-G) c := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

lemma Estimate.mul_bounded {C : ℝ} (h : Estimate l V F c) (k : ∀ᶠ x in l, ‖G x‖ ≤ C) :
    Estimate l V (G*F) c := by
  simpa using (Estimate.of_bound k).mul h

lemma Estimate.mul_subexponential (h : Estimate l V F c) (k : Subexponential l V G) (hcd : d < c) :
    Estimate l V (G*F) d := by
  simpa using (Estimate.of_subexponential k (sub_neg.mpr hcd)).mul h

lemma Subexponential.bounded {C : ℝ} (h : ∀ᶠ x in l, ‖F x‖ ≤ C) (hv : ∀ᶠ x in l, 0 ≤ V x) :
    Subexponential l V F := fun _ hp => (Estimate.of_bound h).weaken hv (neg_nonpos.mpr hp.le)

lemma Subexponential.add (h : Subexponential l V F) (k : Subexponential l V G) : Subexponential l V (F+G) :=
  fun c hc => (h c hc).add (k c hc)

lemma Subexponential.mul (h : Subexponential l V F) (k : Subexponential l V G) : Subexponential l V (F*G) := by
  intro c hc
  rw [show -c = -(c/2) + -(c/2) by ring]
  exact (h (c/2) (half_pos hc)).mul (k (c/2) (half_pos hc))

lemma Subexponential.pow (h : Subexponential l V F) (hv : ∀ᶠ x in l, 0 ≤ V x) (k : ℕ) :
    Subexponential l V (F^k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact bounded (C := 1) (Eventually.of_forall fun _ => by simp) hv
  | succ k ih => rw [pow_succ]; exact ih.mul h

lemma Subexponential.of_norm (h : Subexponential l V F) : Subexponential l V (fun x => (‖F x‖:ℂ)) :=
  fun c hc => (h c hc).mono (Eventually.of_forall fun _ => by simp)

lemma Subexponential.log_bound (h : Subexponential l V F) (hv : Tendsto V l atTop) (hc : 0 < c) :
    ∀ᶠ x in l, Real.log (2+‖F x‖) ≤ c*V x := by
  have hu : Subexponential l V (fun _ => (2:ℂ)) :=
    bounded (C := 2) (Eventually.of_forall fun _ => by simp) (hv.eventually_ge_atTop 0)
  filter_upwards [((hu.add h.of_norm) _ (half_pos hc)).absorb hv (show -c < -(c/2) by linarith)]
    with x hx
  rw [Real.log_le_iff_le_exp (by positivity)]
  simpa [← Complex.ofReal_ofNat,← Complex.ofReal_add,abs_of_nonneg (show 0 ≤ 2+‖F x‖ by positivity)] using hx

end Hilbert16.Expansion


module

public import Hilbert16.Flags.ResponseTransition

@[expose] public section

/-! Exponentially small displacements remain small after local
analytic maps and exponentiation with subexponential values. -/

noncomputable section
open Set Filter Function Topology
namespace Hilbert16.Implicit.Rate
variable {α X Y : Type} {l : Filter α} {U : α → ℝ} {a : ℝ}
  [NormedAddCommGroup X] [NormedAddCommGroup Y] {f g : α → X}

theorem vanishesAt (h : Rate l U a f) (hu : Tendsto U l atTop) (ha : 0 < a) : Tendsto f l (𝓝 0) :=
  squeeze_zero_norm' (h _ (half_lt_self ha))
    (Real.tendsto_exp_atBot.comp (hu.const_mul_atTop_of_neg (neg_neg_of_pos (half_pos ha))))

theorem mul_slow {g : α → Y} {E : Type} [NormedAddCommGroup E] {t : α → E}
    (h : Rate l U a f) (hg : Rate l U 0 g) (he : ∀ᶠ x in l,‖t x‖ ≤ ‖f x‖*‖g x‖) : Rate l U a t := by
  simpa only [add_zero] using h.product hg he

theorem affine_scale {f : α → ℂ} (h : Rate l U a f) (hu : Tendsto U l atTop) (c : ℂ) :
    Rate l U a (fun x => c*f x) :=
  h.mul_slow (const hu c) (.of_forall fun _ => by rw [norm_mul,mul_comm])

theorem summed {I : Type} (hu : Tendsto U l atTop) (s : Finset I) {w : I → α → X}
    (h : ∀ i ∈ s,Rate l U a (w i)) : Rate l U a (fun x => ∑ j ∈ s,w j x) := by
  classical
  induction s using Finset.induction with
  | empty => exact .zero (.of_forall fun _ => Finset.sum_empty)
  | @insert j s hj ih =>
    have ht := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.sum_insert hj] using (h j (Finset.mem_insert_self ..)).add ht hu

theorem slow_pow {f : α → ℝ} (h : Rate l U 0 f) (hu : Tendsto U l atTop) (j : ℕ) :
    Rate l U 0 (fun x => f x ^ j) := by
  induction j with
  | zero => simpa using const hu (1:ℝ)
  | succ j ih => exact ih.mul_slow h (.of_forall fun _ => by rw [pow_succ,norm_mul])

theorem analytic_move [NormedSpace ℂ X] [NormedSpace ℂ Y] [CompleteSpace Y] {F : X → Y} {b : X}
    (h : Rate l U a (fun x => f x - g x)) (hu : Tendsto U l atTop) (ha : 0 < a)
    (hg : Tendsto g l (𝓝 b)) (hf : AnalyticAt ℂ F b) : Rate l U a (fun x => F (f x)-F (g x)) := by
  obtain ⟨K,V,hV,hK⟩ := (hf.contDiffAt (n:=1)).exists_lipschitzOnWith
  have ht : Tendsto f l (𝓝 b) := by simpa only [sub_add_cancel,zero_add] using (h.vanishesAt hu ha).add hg
  refine h.mul_slow (const hu (K:ℝ)) ?_
  filter_upwards [ht.eventually hV,hg.eventually hV] with x hx hy
  rw [Real.norm_of_nonneg K.coe_nonneg,mul_comm,← dist_eq_norm,← dist_eq_norm]
  exact hK.dist_le_mul _ hx _ hy

theorem exp_move {f g : α → ℂ} (h : Rate l U a (fun x => f x-g x)) (hu : Tendsto U l atTop) (ha : 0 < a)
    (hg : Rate l U 0 (fun x => Complex.exp (g x))) :
    Rate l U a (fun x => Complex.exp (f x) - Complex.exp (g x)) := by
  have hh : Rate l U a (fun x => (f x-g x)-0) := by simpa
  have hd := hh.analytic_move hu ha tendsto_const_nhds analyticAt_cexp
  refine hd.mul_slow hg (.of_forall fun x => ?_)
  rw [← norm_mul,sub_mul,← Complex.exp_add,sub_add_cancel,Complex.exp_zero,one_mul]

end Hilbert16.Implicit.Rate

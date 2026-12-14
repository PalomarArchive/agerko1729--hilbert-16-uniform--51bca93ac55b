module

public import Hilbert16.Insertion.Restriction
public import Hilbert16.Reexpansion.Control

@[expose] public section

/-!
# Changes smaller than every power of the floor

When a dependent exponential is moderate at one end only,
its change is negligible if the exponent changes negligibly.
This permits endpoint comparison without bounds between
the two choices of ordinary state (§8.34).
-/

noncomputable section
open Function Set Filter Topology Asymptotics
namespace Hilbert16.Elimination.Floor
variable {ι : Type*} {l : Filter ι} {L : Floor l}
  {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] {u : ι → E} {v : ι → F}

theorem Negligible.of_bigO (h : L.Negligible u) (k : v =O[l] u) : L.Negligible v :=
  negligible_iff.mpr (fun n _ => k.trans_isLittleO (h.littleO n))

theorem Moderate.of_bigO (h : L.Moderate u) (k : v =O[l] u) : L.Moderate v := by
  obtain ⟨c,hc,hk⟩ := k.exists_pos
  exact (moderate_const c).product h (by simpa only [Real.norm_of_nonneg hc.le] using hk.bound)

theorem Negligible.linear [NormedSpace ℝ E] [NormedSpace ℝ F] (h : L.Negligible u) (T : E →L[ℝ] F) :
    L.Negligible (T ∘ u) :=
  h.of_bigO (IsBigO.of_bound ‖T‖ (Eventually.of_forall fun _ => T.le_opNorm _))

theorem negligible_sum {τ : Type*} (s : Finset τ) {f : τ → ι → E} (h : ∀ i ∈ s, L.Negligible (f i)) :
    L.Negligible (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => exact negligible_of_zero (Eventually.of_forall fun _ => Finset.sum_empty)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

variable {f g : ι → ℝ}

theorem Negligible.exp_minus_one (h : L.Negligible f) : L.Negligible (fun i => Real.exp (f i)-1) := by
  apply h.of_bigO (IsBigO.of_bound 2 ?_)
  filter_upwards [h 0] with i hi
  rw [pow_zero,Real.norm_eq_abs] at hi
  exact Real.abs_exp_sub_one_le hi

theorem Negligible.exp_error (h : L.Negligible (fun i => g i - f i)) (hb : L.Moderate (Real.exp ∘ f)) :
    L.Negligible (fun i => Real.exp (g i) - Real.exp (f i)) := by
  apply h.exp_minus_one.product hb
  refine Eventually.of_forall fun i => ?_
  rw [comp_apply,← norm_mul,sub_mul,← Real.exp_add,sub_add_cancel,one_mul]

end Hilbert16.Elimination.Floor

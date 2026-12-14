module

public import Hilbert16.Flags.ResponseOrders

@[expose] public section

/-! Subexponential jets of bounded ordinary inputs
and of the individually varying scale coordinates. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Implicit

variable {ι X Y E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {U : ι → ℝ} (hu : Tendsto U l atTop) {a : ℝ} {n k : ℕ}
    {x : ι → X} {g : ι → Y → E} {f : ι → X → Y}

namespace Orders
variable {p : ι → X → Y}

theorem value (h : Orders l U a n x f) : Rate l U a (fun i => f i (x i)) := by
  refine (h.bound 0 (Nat.zero_le n)).of_le (.of_forall fun i => ?_)
  rw [norm_iteratedFDeriv_zero]

theorem const {v : ι → Y} (h : Rate l U a v) : Orders l U a n x (fun i _ => v i) := by
  refine ⟨.of_forall fun _ => contDiffAt_const,fun k _ => ?_⟩
  rcases eq_or_ne k 0 with rfl|hk
  · exact h.of_le (.of_forall fun _ => by rw [norm_iteratedFDeriv_zero])
  exact Rate.zero (.of_forall fun _ => by rw [iteratedFDeriv_const_of_ne hk,Pi.zero_apply])

include hu

theorem add (h : Orders l U a n x f) (h' : Orders l U a n x p) : Orders l U a n x (f+p) := by
  refine ⟨(h.smooth.and h'.smooth).mono fun _ t => t.1.add t.2,fun k hk => ?_⟩
  refine ((h.bound k hk).add (h'.bound k hk) hu).congr ?_
  filter_upwards [h.smooth,h'.smooth] with i hi hi'
  rw [Pi.add_apply,iteratedFDeriv_add_apply (hi.of_le (by exact_mod_cast hk)) (hi'.of_le (by exact_mod_cast hk))]

theorem sum {I : Type*} (s : Finset I) {t : I → ι → X → Y} (h : ∀ j ∈ s,Orders l U a n x (t j)) :
    Orders l U a n x (∑ j ∈ s,t j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact const (v := fun _ => (0:Y)) (.zero (.of_forall fun _ => rfl))
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h _ (Finset.mem_insert_self ..)).add hu (ih fun _ hk => h _ (Finset.mem_insert_of_mem hk))

theorem analytic [CompleteSpace Y] {b : X} {F : X → Y} (h : AnalyticAt ℝ F b) (ht : Tendsto x l (𝓝 b)) :
    Orders l U 0 n x (fun _ => F) := by
  refine ⟨(ht.eventually h.eventually_analyticAt).mono fun _ h => h.contDiffAt,fun k _ => ?_⟩
  have hg : ContinuousAt (iteratedFDeriv ℝ k F) b := h.contDiffAt.continuousAt_iteratedFDeriv le_rfl
  exact Rate.bounded hu ((hg.tendsto.comp ht).norm.eventually_le_const (lt_add_one _))

theorem linear (h : Orders l U a n x f) (L : Y →L[ℝ] E) : Orders l U a n x (fun i => L ∘ f i) := by
  refine ⟨h.smooth.mono fun i t => L.contDiff.contDiffAt.comp (x i) t,fun k hk => ?_⟩
  rw [← zero_add a]
  refine (Rate.const hu L).product (h.bound k hk) ?_
  filter_upwards [h.smooth] with i hi
  rw [L.iteratedFDeriv_comp_left hi (by exact_mod_cast hk)]
  exact L.norm_compContinuousMultilinearMap_le _

end Orders

end Hilbert16.Flags.Response

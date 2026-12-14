module

public import Hilbert16.Flags.RegisterInverse

@[expose] public section

/-! Assemble a finite tuple of jointly frozen fields at a
single sight, preserving the full mask estimates. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response.Masks.Formula
variable {ι I X Y E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  {l : Filter ι} {x : ι → X} {M : Masks l} {f q : ι → X → Y}

theorem clm [IsScalarTower ℝ ℂ Y] [IsScalarTower ℝ ℂ E] (h : M.Formula x f q) (L : Y →L[ℂ] E) :
    M.Formula x (fun i => L ∘ f i) (fun i => L ∘ q i) :=
  ⟨fun n => (h.pair n).linear (L.restrictScalars ℝ),h.hol.mono fun _ hh => (L.analyticAt _).comp hh,h.agree.fun_comp L⟩

lemma plus {g r : ι → X → Y} (h : M.Formula x f q) (k : M.Formula x g r) :
    M.Formula x (f+g) (q+r) :=
  ⟨fun n => (h.pair n).add (k.pair n),(h.hol.and k.hol).mono fun _ h => h.1.add h.2,h.agree.add k.agree⟩

theorem sum (s : Finset I) {g r : I → ι → X → Y} (h : ∀ i ∈ s,M.Formula x (g i) (r i)) :
    M.Formula x (∑ i ∈ s,g i) (∑ i ∈ s,r i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    exact .pure (fun _ => ExpJets.const _ (ExpBound.const M.large 0)) (.of_forall fun _ => analyticAt_const)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).plus (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem pi [Fintype I] [IsScalarTower ℝ ℂ Y] {g r : ι → X → I → Y}
    (h : ∀ j,M.Formula x (fun i w => g i w j) (fun i w => r i w j)) : M.Formula x g r := by
  classical
  let A := fun j : I => ContinuousLinearMap.pi (fun k : I => if k=j then ContinuousLinearMap.id ℂ Y else 0)
  have he (F : ι → X → I → Y) : (∑ j,fun i => A j ∘ fun w => F i w j) = F := by
    ext i w k
    simp [A]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj;simp [Ne.symm hj]
    simp
  rw [← he g,← he r]
  exact sum Finset.univ (fun j _ => (h j).clm (A j))

end Hilbert16.Flags.Response.Masks.Formula

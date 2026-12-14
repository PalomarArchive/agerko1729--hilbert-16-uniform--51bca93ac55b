module

public import Hilbert16.Insertion.JetTest.Ordinary

@[expose] public section

/-! The mixed bounds needed in all branches and pure jet
vanishing along the chosen directions. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.JetTest
open Elimination Box
variable {D : Box} {u v : D.Scalar} {E : D.Axis}
variable {L : Set D.Axis}

structure Fixed (L : Set D.Axis) (u : D.Scalar) : Prop extends Controlled D u where
  independent : ∀ E∈L,Independent E u

namespace Fixed
variable (h : Fixed L u) (g : Fixed L v)

lemma of_bound (h : Controlled D u) : Fixed ∅ u := ⟨h,by simp⟩
lemma of_pure (h : Controlled D u) (hi : Independent E u) : Fixed {E} u := ⟨h,by simpa⟩
lemma null (h : Smooth D u) (hi : D.JetZero u) : Fixed L u :=
  ⟨Controlled.null h hi,fun E _ k _ => hi k E.dir⟩
lemma const (a : ℝ) : Fixed L (fun _ => a) := by
  refine ⟨Controlled.const a,fun E _ k hk => ?_⟩
  simpa [jet,iteratedDeriv_const,hk.ne'] using (Pure.const (l:=atTop) (E:=E) a).sample k

include h in
lemma congr (he : Germ D v u) : Fixed L v := by
  refine ⟨⟨he.smooth h.smooth,fun k a => ?_⟩,fun E hE k hk =>
    (h.independent E hE k hk).congr' (he.sample k E.dir).symm⟩
  obtain ⟨M,hM⟩ := h.bound k a
  refine ⟨M,?_⟩
  filter_upwards [hM,he.sample k a] with i hi hj
  rwa [hj]

include h g in
lemma add : Fixed L (u+v) := by
  refine ⟨h.toControlled.add g.toControlled,fun E hE k hk => ?_⟩
  have ht := (h.independent E hE k hk).add (g.independent E hE k hk)
  rw [zero_add] at ht
  exact ht.congr' (sample_add h.smooth g.smooth k E.dir).symm

include h g in
lemma mul : Fixed L (u*v) := by
  refine ⟨h.toControlled.mul g.toControlled,fun E hE k hk => ?_⟩
  have ht (j : ℕ) : Tendsto (fun i => (k.choose j:ℝ)*D.sampleJet u j E.dir i*D.sampleJet v (k-j) E.dir i)
      atTop (𝓝 0) := by
    have hh : Tendsto (fun i => D.sampleJet u j E.dir i*D.sampleJet v (k-j) E.dir i) atTop (𝓝 0) := by
      by_cases hj : j=0
      · exact isBoundedUnder_le_mul_tendsto_zero (h.bound _ _) (g.independent E hE _ (by omega))
      exact (h.independent E hE _ (by omega)).zero_mul_isBoundedUnder_le (g.bound _ _)
    simpa only [mul_zero,mul_assoc] using hh.const_mul (k.choose j:ℝ)
  have he := tendsto_finsetSum (Finset.range (k+1)) (fun j _ => ht j)
  rw [Finset.sum_const_zero] at he
  exact he.congr' (sample_mul h.smooth g.smooth k E.dir).symm

lemma sum {ι : Type*} (A : Finset ι) {f : ι → D.Scalar} (h : ∀ i∈A,Fixed L (f i)) :
    Fixed L (fun z => ∑ i∈A,f i z) := by
  classical
  induction A using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact const 0
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma prod {ι : Type*} (A : Finset ι) {f : ι → D.Scalar} (h : ∀ i∈A,Fixed L (f i)) :
    Fixed L (fun z => ∏ i∈A,f i z) := by
  classical
  induction A using Finset.induction with
  | empty => simp only [Finset.prod_empty]; exact const 1
  | insert a S ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self ..)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end Fixed
end Hilbert16.Insertion.JetTest


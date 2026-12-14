module

public import Hilbert16.Insertion.JetTest.Taylor

@[expose] public section

/-! Arithmetic of uniform bounds on ordinary directional jets at the hits. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.JetTest
open Elimination Box
variable {D : Box} {u v : D.Scalar} {E : D.Axis}

def line (u : D.Scalar) (a : D.Y) (i : ℕ) (t : ℝ) := u (D.x i,D.y i+t • a)
def Smooth (D : Box) (u : D.Scalar) := ∀ᶠ i in atTop,AnalyticAt ℝ u (D.atHit i)

lemma Smooth.line (hu : Smooth D u) (a : D.Y) : ∀ᶠ i in atTop,AnalyticAt ℝ (line u a i) 0 := by
  filter_upwards [hu] with i hi
  exact hi.comp_of_eq (analyticAt_const.prod (analyticAt_const.add (analyticAt_id.smul analyticAt_const))) (by simp [atHit])

lemma sample_zero (u : D.Scalar) (a : D.Y) (i : ℕ) : D.sampleJet u 0 a i = u (D.atHit i) := by
  simp [sampleJet,axial,atHit]

lemma sample_add (hu : Smooth D u) (hv : Smooth D v) (k : ℕ) (a : D.Y) :
    D.sampleJet (u+v) k a =ᶠ[atTop] fun i => D.sampleJet u k a i + D.sampleJet v k a i := by
  filter_upwards [hu.line a,hv.line a] with i hi hj
  exact iteratedDeriv_add hi.contDiffAt hj.contDiffAt

lemma sample_mul (hu : Smooth D u) (hv : Smooth D v) (k : ℕ) (a : D.Y) :
    D.sampleJet (u*v) k a =ᶠ[atTop] fun i => ∑ j ∈ Finset.range (k+1),
      (k.choose j : ℝ)*D.sampleJet u j a i*D.sampleJet v (k-j) a i := by
  filter_upwards [hu.line a,hv.line a] with i hi hj
  exact iteratedDeriv_mul hi.contDiffAt hj.contDiffAt

structure Controlled (D : Box) (u : D.Scalar) : Prop where
  smooth : Smooth D u
  bound : D.JetBound u

namespace Controlled

lemma const (c : ℝ) : Controlled D (fun _ => c) :=
  ⟨.of_forall fun _ => analyticAt_const,fun k _ => ⟨‖iteratedDeriv k (fun _ : ℝ => c) 0‖,.of_forall fun _ => le_rfl⟩⟩

lemma null (hu : Smooth D u) (hz : D.JetZero u) : Controlled D u :=
  ⟨hu,fun k a => ⟨1,((hz k a).norm.eventually_le_const (by norm_num))⟩⟩

lemma add (h : Controlled D u) (g : Controlled D v) : Controlled D (u+v) := by
  refine ⟨(h.smooth.and g.smooth).mono (fun _ h => h.1.add h.2),fun k a => ?_⟩
  obtain ⟨M,hM⟩ := h.bound k a
  obtain ⟨N,hN⟩ := g.bound k a
  refine ⟨M+N,?_⟩
  filter_upwards [hM,hN,sample_add h.smooth g.smooth k a] with i hi hj he
  rw [he]; exact (norm_add_le _ _).trans (add_le_add hi hj)

lemma mul (h : Controlled D u) (g : Controlled D v) : Controlled D (u*v) := by
  refine ⟨(h.smooth.and g.smooth).mono (fun _ h => h.1.mul h.2),fun k a => ?_⟩
  choose M hM using fun j => h.bound j a
  choose N hN using fun j => g.bound (k-j) a
  let A := Finset.range (k+1)
  let C := fun j => ‖(k.choose j : ℝ)‖*M j * N j
  have he : ∀ᶠ i in atTop,∀ j∈A,‖(k.choose j : ℝ)*D.sampleJet u j a i*D.sampleJet v (k-j) a i‖ ≤ C j := by
    refine (eventually_all_finset A).mpr (fun j _ => ?_)
    filter_upwards [hM j,hN j] with i hi hj
    rw [norm_mul,norm_mul]
    have := (norm_nonneg _).trans hi
    exact mul_le_mul (mul_le_mul_of_nonneg_left hi (norm_nonneg _)) hj (norm_nonneg _) (by positivity)
  refine ⟨∑ j∈A,C j,?_⟩
  filter_upwards [he,sample_mul h.smooth g.smooth k a] with i hi hj
  rw [hj]; exact (norm_sum_le _ _).trans (Finset.sum_le_sum hi)

lemma pow (h : Controlled D u) (k : ℕ) : Controlled D (u^k) := by
  induction k with
  | zero => rw [pow_zero]; exact const 1
  | succ k ih => rw [pow_succ]; exact ih.mul h

lemma sum {ι : Type*} (A : Finset ι) {f : ι → D.Scalar} (h : ∀ i∈A,Controlled D (f i)) :
    Controlled D (fun z => ∑ i∈A,f i z) := by
  classical
  induction A using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact const 0
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end Controlled
end Hilbert16.Insertion.JetTest


module

public import Hilbert16.Insertion.JetTest.Bounds

@[expose] public section

/-! Limits of pure ordinary jets on a selected transverse axis. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.JetTest
open Elimination Box
variable {D : Box} {u v : D.Scalar} {E : D.Axis}
variable {l : Filter ℕ} {f g : ℝ → ℝ}

structure Pure (E : D.Axis) (l : Filter ℕ) (u : D.Scalar) (f : ℝ → ℝ) : Prop where
  smooth : Smooth D u
  analytic : AnalyticAt ℝ f E.t
  sample : ∀ k,Tendsto (D.sampleJet u k E.dir) l (𝓝 (jet f E.t k))

def Independent (E : D.Axis) (u : D.Scalar) :=
  ∀ k,0<k → Tendsto (D.sampleJet u k E.dir) atTop (𝓝 0)

namespace Pure

lemma fixed {c : ℝ} (hu : Smooth D u) (hi : Independent E u)
    (hl : l ≤ atTop) (hc : Tendsto (u ∘ D.atHit) l (𝓝 c)) :
    Pure E l u (fun _ => c) := by
  refine ⟨hu,analyticAt_const,fun k => ?_⟩
  by_cases he : k = 0
  · subst k
    rw [jet,iteratedDeriv_zero]
    exact hc.congr' (.of_forall fun i => (sample_zero _ _ _).symm)
  simpa [jet,iteratedDeriv_const,he] using (hi k (Nat.pos_of_ne_zero he)).mono_left hl

lemma const (c : ℝ) : Pure E l (fun _ => c) (fun _ => c) := by
  refine ⟨(Controlled.const c).smooth,analyticAt_const,fun k => ?_⟩
  change Tendsto (fun _ => iteratedDeriv k (fun _ : ℝ => c) 0) _ _
  simp only [jet,iteratedDeriv_const]; exact tendsto_const_nhds

lemma null (hu : Smooth D u) (hz : D.JetZero u) (hl : l ≤ atTop) :
    Pure E l u (fun _ => 0) :=
  ⟨hu,analyticAt_const,fun k => by simpa [jet] using (hz k E.dir).mono_left hl⟩

lemma add (h : Pure E l u f) (k : Pure E l v g) (hl : l ≤ atTop) : Pure E l (u+v) (f+g) := by
  refine ⟨(h.smooth.and k.smooth).mono (fun _ h => h.1.add h.2),h.analytic.add k.analytic,fun j => ?_⟩
  rw [jet,iteratedDeriv_add h.analytic.contDiffAt k.analytic.contDiffAt]
  exact ((h.sample j).add (k.sample j)).congr' ((sample_add h.smooth k.smooth j E.dir).symm.filter_mono hl)

lemma mul (h : Pure E l u f) (k : Pure E l v g) (hl : l ≤ atTop) : Pure E l (u*v) (f*g) := by
  refine ⟨(h.smooth.and k.smooth).mono (fun _ h => h.1.mul h.2),h.analytic.mul k.analytic,fun j => ?_⟩
  rw [jet,iteratedDeriv_mul h.analytic.contDiffAt k.analytic.contDiffAt]
  have he := tendsto_finsetSum (Finset.range (j+1)) (fun i _ =>
    ((h.sample i).const_mul (j.choose i:ℝ)).mul (k.sample (j-i)))
  exact he.congr' ((sample_mul h.smooth k.smooth j E.dir).symm.filter_mono hl)

lemma pow (h : Pure E l u f) (hl : l ≤ atTop) (j : ℕ) : Pure E l (u^j) (f^j) := by
  induction j with
  | zero => rw [pow_zero,pow_zero]; exact const 1
  | succ j ih => rw [pow_succ,pow_succ]; exact ih.mul h hl

lemma sum {ι : Type*} (A : Finset ι) {u : ι → D.Scalar} {f : ι → ℝ → ℝ}
    (hl : l ≤ atTop) (h : ∀ i∈A,Pure E l (u i) (f i)) :
    Pure E l (fun z => ∑ i∈A,u i z) (fun t => ∑ i∈A,f i t) := by
  classical
  induction A using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact const 0
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi)) hl

lemma order [l.NeBot] (h : Pure E l u f) (hl : l ≤ atTop) {G : D.Y → ℝ}
    (hg : D.Limits u G) {m : ℕ} (hm : analyticOrderAt f E.t < (m : ℕ∞)) : ∃ k < m,E.Order G k := by
  have he (k : ℕ) : iteratedDeriv k (E.profile G) E.t = iteratedDeriv k f E.t := by
    have hh := tendsto_nhds_unique ((hg.sample k E.dir).mono_left hl) (h.sample k)
    rw [← E.read_coords D.b,Axis.dir,E.axial_vertical] at hh
    exact hh
  obtain ⟨k,hk⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt hm)
  rw [← hk,ENat.natCast_lt_natCast] at hm
  refine ⟨k,hm,(analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (E.analytic_profile hg.ordinary)).mpr ?_⟩
  simp_rw [he]
  exact (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero h.analytic).mp hk.symm

end Pure
end Hilbert16.Insertion.JetTest


module

public import Hilbert16.Insertion.Divisor

@[expose] public section

/-! Testing the order by all ordinary directional derivatives
at the moving hits. No uniform ordinary radius is assumed. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Elimination.Box
variable (B : Box)

def sampleJet (f : B.Scalar) (j : ℕ) (v : B.Y) (i : ℕ) :=
  axial (fun y => f (B.x i,y)) j v (B.y i)

def JetBound (f : B.Scalar) := ∀ j v, ∃ C : ℝ, ∀ᶠ i in atTop, ‖B.sampleJet f j v i‖ ≤ C
def JetZero (f : B.Scalar) := ∀ j v, Tendsto (B.sampleJet f j v) atTop (𝓝 0)

variable {B} {f g : B.Scalar} {h : B.Y → ℝ}

theorem Limits.sample (t : B.Limits f h) (j : ℕ) (v : B.Y) :
    Tendsto (B.sampleJet f j v) atTop (𝓝 (axial h j v B.b)) := (t.jets j v).comp B.hits

theorem Limits.jetBound (t : B.Limits f h) : B.JetBound f :=
  fun j v => ⟨_,(t.sample j v).norm.eventually (eventually_le_nhds (lt_add_one _))⟩

theorem Limits.jetZero (t : B.Limits f (fun _ => 0)) : B.JetZero f := by
  intro j v
  simpa [axial] using t.sample j v

theorem Limits.vanishes (t : B.Limits f h) (u : B.JetZero f) : h =ᶠ[𝓝 B.b] 0 := by
  have ht (j : ℕ) (v : B.Y) : axial h j v B.b = 0 := tendsto_nhds_unique (t.sample j v) (u j v)
  by_contra hn
  obtain ⟨A,m,hm⟩ := t.direction_of_zero hn (by simpa using ht 0 0)
  apply (hm.data t).1
  have hh := ht m (A.e (0,1))
  rw [← A.read_coords B.b] at hh
  exact (A.axial_vertical h A.b A.t m).symm.trans hh

theorem JetZero.mul (hf : B.JetZero f) (hg : B.JetBound g)
    (ha : ∀ᶠ i in atTop, AnalyticAt ℝ f (B.atHit i))
    (hb : ∀ᶠ i in atTop, AnalyticAt ℝ g (B.atHit i)) : B.JetZero (f*g) := by
  intro k v
  let F := fun j i => (k.choose j : ℝ) * B.sampleJet f j v i * B.sampleJet g (k-j) v i
  have hi (j : ℕ) : Tendsto (F j) atTop (𝓝 0) := by
    have ht := (hf j v).const_mul (k.choose j : ℝ)
    rw [mul_zero] at ht
    exact ht.zero_mul_isBoundedUnder_le (hg _ _)
  have ht := tendsto_finsetSum (Finset.range (k+1)) fun j _ => hi j
  rw [Finset.sum_const_zero] at ht
  refine ht.congr' ?_
  filter_upwards [ha,hb] with i ha hb
  let γ := fun t : ℝ => (B.x i,B.y i + t • v)
  have hx : AnalyticAt ℝ γ 0 := analyticAt_const.prod (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
  have he : γ 0 = B.atHit i := by simp [γ,atHit]
  exact (iteratedDeriv_mul (n := k) (ha.comp_of_eq hx he).contDiffAt (hb.comp_of_eq hx he).contDiffAt).symm

end Hilbert16.Elimination.Box

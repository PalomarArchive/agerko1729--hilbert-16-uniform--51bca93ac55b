module

public import Hilbert16.Flags.TreeSubstitution
public import Hilbert16.Flags.HolomorphicWords

@[expose] public section

/-!
# The full formal tree of a bounded analytic operation

An operation is a holomorphic germ at the value of the ordinary
zero leaf. At each level its divided derivatives become the
operations on the zero children. At depth zero these germs are
complexPulled back by the ordinary analytic map. The resulting array
has nonnegative formal order.
-/

noncomputable section
open Function Filter Topology
namespace Hilbert16.Flags
open TrialSegment
namespace AnalyticGerm
variable {I : Type} [Fintype I] [DecidableEq I] {v : I → ℂ}

def wordDiff : List I → AnalyticGerm ℂ ℂ v → AnalyticGerm ℂ ℂ v
  | [], f => f
  | i :: w, f => diff (Pi.single i 1) (wordDiff w f)

theorem wordDiff_of {H : (I → ℂ) → ℂ} (h : AnalyticAt ℂ H v) (w : List I) :
    wordDiff w (of H h) = of (holoWord H w) (analytic_word h w) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [wordDiff,ih,diff_of]
    rfl

def opJet (f : AnalyticGerm ℂ ℂ v) (w : List I) : AnalyticGerm ℂ ℂ v :=
  constant v (w.length.factorial : ℂ)⁻¹ * wordDiff w f

@[simp] theorem opJet_nil (f : AnalyticGerm ℂ ℂ v) : opJet f [] = f := by
  simp [opJet,wordDiff]

theorem opJet_of {H : (I → ℂ) → ℂ} (h : AnalyticAt ℂ H v) (w : List I) :
    opJet (of H h) w = of (fun z => (w.length.factorial : ℂ)⁻¹ * holoWord H w z)
      (analyticAt_const.fun_mul (analytic_word h w)) := by
  rw [opJet,wordDiff_of]
  rfl

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {a : E}
  (c : I → AnalyticGerm 𝕜 ℂ a)

def argument (z : E) : I → ℂ := fun i => (c i).rep z
def point : I → ℂ := fun i => value a (c i)

omit [DecidableEq I] in
theorem argument_analytic : AnalyticAt 𝕜 (argument c) a := AnalyticAt.pi (fun i => (c i).analytic)

omit [DecidableEq I] [Fintype I] in
@[simp] theorem argument_point : argument c a = point c := funext fun i => rep_center (c i)

omit [DecidableEq I] in
theorem complexPull_analytic {H : (I → ℂ) → ℂ} (h : AnalyticAt ℂ H (point c)) :
    AnalyticAt 𝕜 (H ∘ argument c) a := by
  rw [← argument_point] at h
  exact (h.restrictScalars (𝕜 := 𝕜)).comp (argument_analytic c)

def complexPull (f : AnalyticGerm ℂ ℂ (point c)) : AnalyticGerm 𝕜 ℂ a :=
  of (f.rep ∘ argument c) (complexPull_analytic c f.analytic)

omit [DecidableEq I] in
theorem complexPull_of {H : (I → ℂ) → ℂ} (h : AnalyticAt ℂ H (point c)) :
    complexPull c (of H h) = of (H ∘ argument c) (complexPull_analytic c h) := by
  apply (of_eq _ _).mpr
  have he := (argument_analytic c).continuousAt.tendsto
  rw [argument_point] at he
  exact (rep_of h).comp_tendsto he

def complexPullHom : AnalyticGerm ℂ ℂ (point c) →+* AnalyticGerm 𝕜 ℂ a where
  toFun := complexPull c
  map_zero' := complexPull_of c (analyticAt_const (v := (0:ℂ)))
  map_one' := complexPull_of c (analyticAt_const (v := (1:ℂ)))
  map_add' f g := by rw [← of_rep f,← of_rep g,← of_add,complexPull_of,complexPull_of,complexPull_of]; rfl
  map_mul' f g := by rw [← of_rep f,← of_rep g,← of_mul,complexPull_of,complexPull_of,complexPull_of]; rfl

variable {n : ℕ} (Y : I → Series n (AnalyticGerm 𝕜 ℂ a)) (hy : ∀ i, (Y i).Nonnegative)

def applyTree (f : AnalyticGerm ℂ ℂ (point (fun i => (Y i).coeff 0))) :
    Series n (AnalyticGerm 𝕜 ℂ a) :=
  Series.treeApply opJet (complexPull (fun i => (Y i).coeff 0)) Y hy f

theorem applyTree_nonnegative (f : AnalyticGerm ℂ ℂ (point (fun i => (Y i).coeff 0))) :
    (applyTree Y hy f).Nonnegative := Series.treeApply_nonnegative _ _ _ _ _

theorem applyTree_zero (f : AnalyticGerm ℂ ℂ (point (fun i => (Y i).coeff 0))) :
    (applyTree Y hy f).coeff 0 = complexPull (fun i => (Y i).coeff 0) f :=
  Series.treeApply_coeff_zero _ _ _ _ _ opJet_nil

end AnalyticGerm
end Hilbert16.Flags

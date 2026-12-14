module

public import Hilbert16.Elimination.Newton

@[expose] public section

/-!
# Analytic determination of a regular root on an open domain

The domain of independent inputs can be disconnected or unbounded.
Uniqueness in the common ball fixes the branch on every input.
-/

noncomputable section
open Function Filter Metric Set Topology
open scoped ContDiff
namespace Hilbert16.Elimination

variable {𝕜 E P : Type*} [RCLike 𝕜]
  [NormedAddCommGroup P] [NormedSpace 𝕜 P]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- One ball and one inverse derivative work over the entire input set. -/
structure RootBox (U : Set P) (F : P × E → E) (A : E →L[𝕜] E) (x : E) (r : ℝ) : Prop where
  openSet : IsOpen U
  analytic : ∀ p ∈ U, ∀ y ∈ closedBall x r, AnalyticAt 𝕜 F (p,y)
  localNewton : ∀ p ∈ U, Newton (fun y => F (p,y)) A x r
  room : ∀ p ∈ U, ‖A (F (p,x))‖ < r/2

namespace RootBox
variable [NormedSpace ℝ E] [CompleteSpace E]
  {U : Set P} {F : P × E → E} {A : E →L[𝕜] E} {x : E} {r : ℝ} (B : RootBox U F A x r)
  {p : P}

include B in
theorem exists_root (hp : p ∈ U) : ∃ y ∈ ball x r, F (p,y) = 0 := by
  obtain ⟨y,hy,he,_⟩ := (B.localNewton p hp).solve (p := 0) (by simpa using B.room p hp)
  exact ⟨y,hy,he⟩

def root (p : P) : E := by
  classical
  exact if hp : p ∈ U then (B.exists_root hp).choose else x

theorem spec (hp : p ∈ U) : B.root p ∈ ball x r ∧ F (p,B.root p) = 0 := by
  rw [root,dite_eq_left hp]
  exact (B.exists_root hp).choose_spec

theorem unique (hp : p ∈ U) {y : E} (hy : y ∈ closedBall x r) (he : F (p,y) = 0) :
    B.root p = y :=
  (B.localNewton p hp).injOn (ball_subset_closedBall (B.spec hp).1) hy ((B.spec hp).2.trans he.symm)

theorem displacement (hp : p ∈ U) {y : E} (hy : y ∈ closedBall x r) :
    dist y (B.root p) ≤ 2 * ‖A (F (p,y))‖ := by
  have hh := (B.localNewton p hp).distance hy (ball_subset_closedBall (B.spec hp).1)
  simpa only [(B.spec hp).2,sub_zero] using hh

/-- The pointwise solution agrees locally with the analytic implicit
function. It therefore supplies one determination over any connected
test contained in U. -/
theorem analytic_root [CompleteSpace P] [FiniteDimensional 𝕜 E] : AnalyticOnNhd 𝕜 B.root U := by
  intro p hp
  obtain ⟨hy,he⟩ := B.spec hp
  have hm := ball_subset_closedBall hy
  have ha := B.analytic p hp _ hm
  have hc : ContDiffAt 𝕜 ω F (p,B.root p) := ha.contDiffAt
  have hi : ((fderiv 𝕜 F (p,B.root p)).comp (ContinuousLinearMap.inr 𝕜 P E)).IsInvertible := by
    have hf : fderiv 𝕜 (fun v => F (p,v)) (B.root p) =
        (fderiv 𝕜 F (p,B.root p)).comp (ContinuousLinearMap.inr 𝕜 P E) :=
      (ha.differentiableAt.hasFDerivAt.comp (B.root p) (hasFDerivAt_prodMk_right p _)).fderiv
    rw [← hf]
    exact (B.localNewton p hp).regular hm
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let g := hc.implicitFunction hn hi
  have h₀ : g p = B.root p := hc.implicitFunction_apply_self hn hi
  have h₁ : AnalyticAt 𝕜 g p := (hc.contDiffAt_implicitFunction hn hi).analyticAt
  have h₂ : ∀ᶠ q in 𝓝 p, F (q,g q) = F (p,B.root p) := hc.eventually_apply_implicitFunction hn hi
  rw [he] at h₂
  rw [← h₀] at hy
  refine h₁.congr ?_
  filter_upwards [B.openSet.eventually_mem hp,h₂,h₁.continuousAt.eventually (isOpen_ball.eventually_mem hy)]
    with q hq hval hroom
  exact (B.unique hq (ball_subset_closedBall hroom) hval).symm

/-- A residual bound transports through a selected root. -/
theorem stability {F' : P × E → E} {A' : E →L[𝕜] E} (B' : RootBox U F' A' x r)
    (hp : p ∈ U) {ε : ℝ} (he : ∀ y ∈ closedBall x r, ‖F (p,y) - F' (p,y)‖ ≤ ε) :
    dist (B'.root p) (B.root p) ≤ 2 * ‖A‖ * ε := by
  obtain ⟨hy,hz⟩ := B'.spec hp
  have hh := ball_subset_closedBall hy
  have hl := he _ hh
  rw [hz,sub_zero] at hl
  calc
    _ ≤ _ := B.displacement hp hh
    _ ≤ 2 * (‖A‖ * ε) := mul_le_mul_of_nonneg_left
      ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_left hl (norm_nonneg _))) (by norm_num)
    _ = _ := (mul_assoc _ _ _).symm

end RootBox
end Hilbert16.Elimination

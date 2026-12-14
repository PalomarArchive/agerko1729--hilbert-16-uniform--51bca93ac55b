module

public import Hilbert16.Implicit.Trial
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-!
# A single determination over moving tubes (§6.29)

The interior hypothesis is on the graph of the tube as a set of
input-state pairs. This includes intervals and polydiscs of
continuously varying radii when the selected root is in the interior.
-/

noncomputable section
open Function Filter Metric Set Topology
open scoped ContDiff NNReal
namespace Hilbert16.Implicit

variable {P E : Type*} [NormedAddCommGroup P] [NormedAddCommGroup E]
  {K : P × E → E} {T : Set (P × E)} {p : P} {s : P → E}

/-- The selected root is unique in the whole tube. -/
structure Selection (T : Set (P × E)) (K : P × E → E) (s : P → E) : Prop where
  atRoot : ∀ p y, (p,y) ∈ T → (p,s p) ∈ T ∧ K (p,s p) = 0
  unique : ∀ p y, (p,y) ∈ T → K (p,y) = 0 → y = s p

omit [NormedAddCommGroup P] in
theorem selection [NormedSpace ℝ E] [CompleteSpace E] (A : E →L[ℝ] E) (θ : ℝ≥0)
    (h : ∀ p y, (p,y) ∈ T → Trial (fun v => K (p,v)) A θ {v | (p,v) ∈ T})
    (x : P → E) (r : P → ℝ)
    (hb : ∀ p y, (p,y) ∈ T → 0 ≤ r p ∧ closedBall (x p) (r p) ⊆ {v | (p,v) ∈ T} ∧
      ‖A (K (p,x p))‖ ≤ (1-θ)*r p) :
    ∃ s, Selection T K s ∧ ∀ p y, (p,y) ∈ T → s p ∈ closedBall (x p) (r p) := by
  classical
  have he (p : P) : ∃ a, ∀ y, (p,y) ∈ T →
      (p,a) ∈ T ∧ K (p,a) = 0 ∧ (K (p,y) = 0 → y = a) ∧ a ∈ closedBall (x p) (r p) := by
    by_cases hp : ∃ y, (p,y) ∈ T
    · obtain ⟨y,hy⟩ := hp
      obtain ⟨hr,hm,hc⟩ := hb _ _ hy
      obtain ⟨a,ha,he,hu⟩ := (h _ _ hy).solve hr hm hc
      exact ⟨a,fun z hz => ⟨hm ha,he,hu _ hz,ha⟩⟩
    exact ⟨0,fun y hy => (hp ⟨y,hy⟩).elim⟩
  choose s hs using he
  exact ⟨s,⟨fun p y hy => ⟨(hs p y hy).1,(hs p y hy).2.1⟩,
    fun p y hy => (hs p y hy).2.2.1⟩,fun p y hy => (hs p y hy).2.2.2⟩

namespace Selection
variable (H : Selection T K s)
include H

theorem solves (ht : T ∈ 𝓝 (p,s p)) : ∀ᶠ q in 𝓝 p, K (q,s q) = 0 := by
  have hc : ContinuousAt (fun q => (q,s p)) p := continuousAt_id.prodMk continuousAt_const
  exact (hc.eventually ht).mono fun q hq => (H.atRoot _ _ hq).2

theorem smooth {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 P] [NormedSpace 𝕜 E]
    [CompleteSpace P] [CompleteSpace E]
    (ht : T ∈ 𝓝 (p,s p)) {n : WithTop ℕ∞} (hn : n ≠ 0) (hK : ContDiffAt 𝕜 n K (p,s p))
    (hi : (fderiv 𝕜 (fun y => K (p,y)) (s p)).IsInvertible) : ContDiffAt 𝕜 n s p := by
  have h₀ := (H.atRoot _ _ (mem_of_mem_nhds ht)).2
  have he : fderiv 𝕜 (fun y => K (p,y)) (s p) =
      (fderiv 𝕜 K (p,s p)).comp (ContinuousLinearMap.inr 𝕜 P E) :=
    ((hK.differentiableAt hn).hasFDerivAt.comp (s p) (hasFDerivAt_prodMk_right p _)).fderiv
  rw [he] at hi
  let g := hK.implicitFunction hn hi
  have h₁ : g p = s p := hK.implicitFunction_apply_self hn hi
  have h₂ : ContDiffAt 𝕜 n g p := hK.contDiffAt_implicitFunction hn hi
  have h₃ : ∀ᶠ q in 𝓝 p, K (q,g q) = 0 := by
    simpa only [h₀] using hK.eventually_apply_implicitFunction hn hi
  rw [← h₁] at ht
  refine h₂.congr_of_eventuallyEq ?_
  filter_upwards [(continuousAt_id.prodMk h₂.continuousAt).eventually ht,h₃] with q hq he
  exact (H.unique q _ hq he).symm

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] [CompleteSpace P]
  {A : E →L[ℝ] E} {θ : ℝ≥0} {n : WithTop ℕ∞}

theorem contDiffAt [NormedSpace ℝ P] (ht : T ∈ 𝓝 (p,s p))
    (h : Trial (fun y => K (p,y)) A θ {v | (p,v) ∈ T})
    (hn : n ≠ 0) (hK : ContDiffAt ℝ n K (p,s p)) : ContDiffAt ℝ n s p := by
  obtain ⟨e,he,_⟩ := h.inverse (x := s p) (show (p,s p) ∈ T from mem_of_mem_nhds ht)
  exact H.smooth ht hn hK ⟨e,he⟩

/-- Complex analyticity follows even when the contraction estimate
was proved for the real Jacobian. -/
theorem analyticAt [NormedSpace ℂ P] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    (ht : T ∈ 𝓝 (p,s p)) (h : Trial (fun y => K (p,y)) A θ {v | (p,v) ∈ T})
    (hK : AnalyticAt ℂ K (p,s p)) : AnalyticAt ℂ s p := by
  obtain ⟨e,he,_⟩ := h.inverse (x := s p) (show (p,s p) ∈ T from mem_of_mem_nhds ht)
  have hf : DifferentiableAt ℂ (fun y => K (p,y)) (s p) :=
    hK.differentiableAt.comp _ ((differentiableAt_const _).prodMk differentiableAt_id)
  have hv := (hf.hasFDerivAt.restrictScalars ℝ).fderiv
  have hi : (fderiv ℂ (fun y => K (p,y)) (s p)).IsInvertible := by
    apply ContinuousLinearMap.IsInvertible.of_isHomeomorph
    change IsHomeomorph ((fderiv ℂ (fun y => K (p,y)) (s p)).restrictScalars ℝ : E → E)
    rw [← hv,← he]
    exact e.toHomeomorph.isHomeomorph
  exact (H.smooth (n := ω) ht (by simp) hK.contDiffAt hi).analyticAt

end Selection
end Hilbert16.Implicit

module

public import Hilbert16.Implicit.Seam

@[expose] public section

/-! The moving-tube estimates imply regularity and control of
the inverse needed in Lemma 6.30. -/

noncomputable section
open Function Set Filter Topology
open scoped NNReal
namespace Hilbert16.Implicit

variable {P E : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [CompleteSpace P] [FiniteDimensional ℝ E] [CompleteSpace E]
  {K : P × E → E} {T : Set (P × E)} {s : P → E} {p : P}
  {A : E →L[ℝ] E} {θ : ℝ≥0}

theorem Selection.regularAt (H : Selection T K s) (ht : T ∈ 𝓝 (p,s p))
    (hb : Trial (fun y => K (p,y)) A θ {v | (p,v) ∈ T})
    (hK : ContDiffAt ℝ 1 K (p,s p)) :
    RegularAt K s p ∧ ‖Ring.inverse (ds K (p,s p))‖ ≤ ‖A‖/(1-θ) := by
  have he : fderiv ℝ (fun y => K (p,y)) (s p) = ds K (p,s p) :=
    ((hK.differentiableAt one_ne_zero).hasFDerivAt.comp (s p) (hasFDerivAt_prodMk_right p _)).fderiv
  obtain ⟨e,hi,he'⟩ := hb.inverse (x := s p) (show (p,s p) ∈ T from mem_of_mem_nhds ht)
  have hunit : (e.toUnit : E →L[ℝ] E) = ds K (p,s p) := hi.trans he
  refine ⟨⟨H.solves ht,(H.contDiffAt ht hb one_ne_zero hK).differentiableAt one_ne_zero,
    hK.differentiableAt one_ne_zero,⟨_,hunit⟩⟩,?_⟩
  rw [← hunit,Ring.inverse_unit]
  exact he'

theorem Selection.regularAlong {ι : Type*} {l : Filter ι} {U : ι → ℝ} {x : ι → P}
    (H : Selection T K s) (hU : Tendsto U l atTop)
    (ht : ∀ᶠ i in l, ∀ᶠ p in 𝓝 (x i), T ∈ 𝓝 (p,s p) ∧
      Trial (fun y => K (p,y)) A θ {v | (p,v) ∈ T} ∧ ContDiffAt ℝ 1 K (p,s p)) :
    RegularAlong l U x K s := by
  refine ⟨ht.mono fun _ hi => hi.mono fun p hp => (H.regularAt hp.1 hp.2.1 hp.2.2).1,?_⟩
  apply Rate.bounded hU (B := ‖A‖/(1-θ))
  filter_upwards [ht] with i hi
  obtain ⟨h₁,h₂,h₃⟩ := hi.self_of_nhds
  exact (H.regularAt h₁ h₂ h₃).2

end Hilbert16.Implicit

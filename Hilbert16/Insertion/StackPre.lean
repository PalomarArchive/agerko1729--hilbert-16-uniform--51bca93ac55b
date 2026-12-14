module

public import Hilbert16.Insertion.StackRow

@[expose] public section

/-! Pull an ordered step through a linear projection intertwining
the ordinary slices. This permits all insertions to precede the solves. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {P V E Q T H : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

namespace Split
variable {A : Split V E} {C : Split T H} {z : ℕ → Q × H} {x : ℕ → P × E}
    {f : P × V → ℝ} {s : P × E → ℝ}

theorem Regular.pre (L : Q × T →L[ℝ] P × V) (M : Q × H →L[ℝ] P × E)
    (he : M ∘ z =ᶠ[atTop] x) (hu : L ∘ C.plan (s ∘ M) = A.plan s ∘ M)
    (hv : L (0,C.dir) = (0,A.dir)) (h : A.Regular x f s) :
    C.Regular z (f ∘ L) (s ∘ M) := by
  have hc : L ∘ C.plan (s ∘ M) ∘ z =ᶠ[atTop] A.plan s ∘ x := by
    rw [← comp_assoc,hu,comp_assoc]; exact he.fun_comp _
  have ht : Tendsto L (map (C.plan (s ∘ M) ∘ z) atTop) (map (A.plan s ∘ x) atTop) :=
    tendsto_map'_iff.mpr (tendsto_map.congr' hc.symm)
  obtain ⟨c,hr⟩ := h.limit
  obtain ⟨d,hd,hs⟩ := h.slope
  refine ⟨⟨c,hr.congr' (he.symm.fun_comp s)⟩,?_,?_,h.core.pre L ht,d,hd,hs.congr' ?_⟩
  · filter_upwards [h.root,he] with i hi he
    exact hi.comp_of_eq (M.analyticAt _) he
  · rw [comp_assoc,hu,← comp_assoc]
    filter_upwards [he,h.eqn] with i hi he
    change M (z i) = x i at hi
    rw [← hi] at he
    exact (M.continuous.tendsto _).eventually he
  filter_upwards [hc,tendsto_map.eventually h.core.analytic] with i hi hf
  let q := C.plan (s ∘ M) (z i)
  change L q = A.plan s (x i) at hi
  change fderiv ℝ f (A.plan s (x i)) (0,A.dir) = fderiv ℝ (f ∘ L) q (0,C.dir)
  change AnalyticAt ℝ f (A.plan s (x i)) at hf
  rw [← hi] at hf ⊢
  rw [fderiv_comp q hf.differentiableAt L.differentiableAt,L.fderiv,ContinuousLinearMap.comp_apply,hv]

end Split

end Hilbert16.Insertion

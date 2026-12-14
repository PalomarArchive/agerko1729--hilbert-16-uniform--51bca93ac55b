module

public import Hilbert16.Rank.Graph
public import Hilbert16.Rank.Multiplier
public import Hilbert16.Rank.Division

@[expose] public section

/-!
# Rank and local containment at a cyclic target (Proposition 13.46)

Parameters are fixed throughout. The joint coordinates are the
graph equations and the transverse coordinates at the cuts.
The criterion `regular_block` obtains their independence from
the auxiliary columns of the graph block. Tangential directions
need no choice of basis.
-/

open Set Filter Function
open scoped Topology

namespace Hilbert16

noncomputable section

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open Cyclic

/-- Local data for the mismatch identity of Hypothesis 13.44.
The endpoint E is the one to be used in analytic continuation
along the regular component. -/
structure CyclicMismatch (F : X → Y) (E : X → Dulac.Plane) (C : Set Dulac.Plane) (x : X) where
  k : ℕ
  n : ℕ
  split : Y ≃L[ℝ] (Fin n → ℝ) × Rows k
  r : X → Rows k
  W : X → Rows k
  H : Fin (k+1) → ℝ → ℝ
  transverse : AnalyticAt ℝ r x
  base : r x = 0
  weight : AnalyticAt ℝ W x
  weight_ne : ∀ i, W x i ≠ 0
  analytic : ∀ i, AnalyticAt ℝ (H i) 0
  fixes : ∀ i, H i 0 = 0
  multiplier : ∏ i, deriv (H i) 0 ≠ 1
  coordinates : Surjective ((fderiv ℝ (fun y => (split (F y)).1) x).prod (fderiv ℝ r x))
  identity : ∀ᶠ y in 𝓝 x, (split (F y)).1 = 0 → (split (F y)).2 = W y * mismatch H (r y)
  plaque : ∀ᶠ y in 𝓝 x, r y = 0 → E y ∈ C

namespace CyclicMismatch

variable {F : X → Y} {E : X → Dulac.Plane} {C : Set Dulac.Plane} {x : X}
  (M : CyclicMismatch F E C x)

/-- On the graph, all tangential cut positions are free and all
transverse cut coordinates vanish. -/
theorem locus : ∀ᶠ y in 𝓝 x, F y = 0 ↔ (M.split (F y)).1 = 0 ∧ M.r y = 0 := by
  have hi := isolated M.analytic M.fixes M.multiplier
  have ht : Tendsto M.r (𝓝 x) (𝓝 0) := M.base ▸ M.transverse.continuousAt.tendsto
  have hw : ∀ᶠ y in 𝓝 x, ∀ i, M.W y i ≠ 0 :=
    eventually_all.mpr fun i => (analyticAt_pi_iff.mp M.weight i).continuousAt.eventually_ne (M.weight_ne i)
  filter_upwards [M.identity,ht.eventually hi,hw] with y hy hr hw'
  constructor
  · intro h
    have h₀ : M.split (F y) = 0 := by rw [h,map_zero]
    refine ⟨congrArg Prod.fst h₀,hr ?_⟩
    have he : M.W y * mismatch M.H (M.r y) = 0 :=
      (hy (congrArg Prod.fst h₀)).symm.trans (congrArg Prod.snd h₀)
    ext i
    exact (mul_eq_zero.mp (congrFun he i)).resolve_left (hw' i)
  rintro ⟨hg,hr'⟩
  apply M.split.injective
  rw [map_zero]
  refine Prod.ext hg ?_
  rw [hy hg,hr',zero M.fixes,mul_zero]
  rfl

include M in
/-- The two conclusions of Proposition 13.46 used for counting. -/
theorem rank (ha : AnalyticAt ℝ F x) (hz : F x = 0) :
    Surjective (fderiv ℝ F x) ∧ ∀ᶠ y in 𝓝 x, F y = 0 → E y ∈ C := by
  have hae := (M.split.toContinuousLinearMap.analyticAt (F x)).comp ha
  let G := fun y => (M.split (F y)).1
  let L := fun y => (M.split (F y)).2
  have hG : AnalyticAt ℝ G x := analyticAt_fst.comp hae
  have hL : AnalyticAt ℝ L x := analyticAt_snd.comp hae
  have h := rank_on_graph hG M.transverse hL M.weight (by simp [G,hz]) M.base M.coordinates
    M.weight_ne M.analytic M.fixes M.multiplier M.identity
  have hd := (hG.differentiableAt.hasFDerivAt.prodMk hL.differentiableAt.hasFDerivAt).unique
    (M.split.hasFDerivAt.comp x ha.differentiableAt.hasFDerivAt)
  rw [hd] at h
  refine ⟨?_,?_⟩
  · intro y
    obtain ⟨z,hz'⟩ := h (M.split y)
    exact ⟨z,M.split.injective hz'⟩
  filter_upwards [M.locus,M.plaque] with y h₁ h₂ hy
  exact h₂ (h₁.mp hy).2

end CyclicMismatch
end
end Hilbert16

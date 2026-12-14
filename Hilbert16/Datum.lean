module

public import Hilbert16.Margins
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# Analytic systems with parameters (§3.1)

All coordinates of the open set are independent. The split between
parameters and unknowns appears in the definition of the fibre and its
Jacobian. Vector spaces of dimension zero are allowed throughout.
-/

noncomputable section
open Set Filter Function
open scoped Topology

namespace Hilbert16

variable {P X Y : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem analytic_bilin {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (B : P →L[ℝ] X →L[ℝ] Y) {f : A → P} {g : A → X} {a : A}
    (hf : AnalyticAt ℝ f a) (hg : AnalyticAt ℝ g a) :
    AnalyticAt ℝ (fun z => B (f z) (g z)) a :=
  (B.analyticAt_bilinear _).comp₂ hf hg

def jac (f : P × X → Y) (z : P × X) : X →L[ℝ] Y :=
  (fderiv ℝ f z).comp (ContinuousLinearMap.inr ℝ P X)

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem jac_eq {f : P × X → Y} {p : P} {x : X} (h : AnalyticAt ℝ f (p,x)) :
    jac f (p,x) = fderiv ℝ (fun u => f (p,u)) x :=
  ((h.differentiableAt.hasFDerivAt.comp x (hasFDerivAt_prodMk_right p x)).fderiv).symm

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ X] in
theorem analytic_jac {f : P × X → Y} {z : P × X} (h : AnalyticAt ℝ f z) :
    AnalyticAt ℝ (jac f) z :=
  analytic_bilin (ContinuousLinearMap.compL ℝ X (P × X) Y) h.fderiv analyticAt_const

def determinant (A : X →L[ℝ] X) : ℝ := LinearMap.det A.toLinearMap

theorem determinant_ne_zero (A : X →L[ℝ] X) : determinant A ≠ 0 ↔ Bijective A := by
  unfold determinant
  rw [← isUnit_iff_ne_zero, ← LinearMap.isUnit_iff_isUnit_det, Module.End.isUnit_iff]
  rfl

theorem analytic_determinant (A : X →L[ℝ] X) : AnalyticAt ℝ determinant A := by
  classical
  let b := Module.finBasis ℝ X
  have heq : determinant = fun B : X →L[ℝ] X =>
      (LinearMap.toMatrix b b B.toLinearMap).det := by
    funext B
    exact (LinearMap.det_toMatrix b _).symm
  rw [heq]
  simp_rw [Matrix.det_apply', LinearMap.toMatrix_apply]
  apply Finset.analyticAt_fun_sum
  intro σ _
  apply analyticAt_const.mul
  apply Finset.analyticAt_fun_prod
  intro i _
  let c := LinearMap.toContinuousLinearMap (b.coord (σ i))
  exact (c.analyticAt _).comp ((ContinuousLinearMap.apply ℝ X (b i)).analyticAt A)

structure Datum (P X Y : Type)
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  dom : Domain (P × X)
  f : P × X → Y
  analytic : AnalyticOnNhd ℝ f dom.U

namespace Datum
variable (D : Datum P X Y)

def slice (p : P) : Domain X :=
  D.dom.pull (fun x => (p,x)) (fun _ => analyticAt_const.prod analyticAt_id)

def eqn (p : P) (x : X) : Y := D.f (p,x)

def fibre (p : P) : Set X := {x | (p,x) ∈ D.dom.U ∧ D.f (p,x) = 0}

def FullRank : Prop := ∀ p x, x ∈ D.fibre p → Surjective (jac D.f (p,x))

def RegularSquare : Prop := ∀ p x, x ∈ D.fibre p → Bijective (jac D.f (p,x))

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem analytic_eqn (p : P) : AnalyticOnNhd ℝ (D.eqn p) (D.slice p).U :=
  fun x hx => (D.analytic (p,x) hx).comp (analyticAt_const.prod analyticAt_id)

def rho (z : P × X) : ℝ := (D.slice z.1).barrier z.2

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ Y] in
theorem analytic_rho : AnalyticOnNhd ℝ D.rho D.dom.U := by
  intro z hz
  exact (analyticAt_const.add ((Domain.analytic_quad z.2).comp analyticAt_snd)).add
    (Finset.univ.analyticAt_fun_sum fun i _ =>
      ((D.dom.analytic i z hz).inv (D.dom.positive i z hz).ne').fun_pow 2)

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ Y] in
theorem compact_fibre_sublevel (p : P) (ℓ : StrongDual ℝ X) (c : ℝ) :
    IsCompact {z : D.fibre p | (D.slice p).tilted ℓ z.val ≤ c} := by
  let K := {x | x ∈ (D.slice p).U ∧ (D.slice p).tilted ℓ x ≤ c}
  have hK : IsCompact K := (D.slice p).compact_sublevel ℓ c
  apply Subtype.isCompact_iff.mpr
  have he : Subtype.val '' {z : D.fibre p | (D.slice p).tilted ℓ z.val ≤ c} =
      K ∩ D.eqn p ⁻¹' {0} := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z.property.1, hz⟩, z.property.2⟩
    · rintro ⟨⟨hu, hx⟩, h0⟩
      exact ⟨⟨x, hu, h0⟩, hx, rfl⟩
  rw [he]
  apply hK.of_isClosed_subset _ inter_subset_left
  exact ((D.analytic_eqn p).continuousOn.mono (fun _ hx => hx.1)
    ).preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ Y] in
/-- Lemma 3.4 on a fibre. The parameter-dependent additive constant is omitted. -/
theorem component_minimum (p : P) (ℓ : StrongDual ℝ X) (a : D.fibre p) :
    ∃ z ∈ connectedComponent a,
      IsMinOn (fun u : D.fibre p => (D.slice p).tilted ℓ u.val) (connectedComponent z) z := by
  let φ := fun u : D.fibre p => (D.slice p).tilted ℓ u.val
  let K := {z | φ z ≤ φ a} ∩ connectedComponent a
  have hK : IsCompact K := (D.compact_fibre_sublevel p ℓ _).inter_right isClosed_connectedComponent
  have ha : a ∈ K := ⟨show φ a ≤ φ a from le_rfl, mem_connectedComponent⟩
  have hc : Continuous φ := continuous_iff_continuousAt.mpr fun z =>
    ((D.slice p).analytic_tilted ℓ _ z.property.1).continuousAt.comp
      continuous_subtype_val.continuousAt
  obtain ⟨z, hz, hm⟩ := hK.exists_isMinOn ⟨a, ha⟩ hc.continuousOn
  refine ⟨z, hz.2, ?_⟩
  rw [← connectedComponent_eq hz.2]
  apply isMinOn_iff.mpr
  intro u hu
  by_cases hle : φ u ≤ φ a
  · exact isMinOn_iff.mp hm u ⟨hle, hu⟩
  · exact (show φ z ≤ φ a from hz.1).trans (le_of_not_ge hle)

end Datum
end Hilbert16

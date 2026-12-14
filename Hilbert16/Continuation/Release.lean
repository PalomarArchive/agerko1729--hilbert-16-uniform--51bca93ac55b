module

public import Hilbert16.Continuation.Graph
public import Hilbert16.SmallSublevels

@[expose] public section

/-!
# Counting on a regular implicit sheet

A fixed finite differential system whose output is evaluated on
the sheet is lifted to polynomial equations in independent jets.
Expanded equations replace the old equations. The new roots
remain isolated in the entire enlarged space.
-/

noncomputable section
open Filter Function Set Topology
namespace Hilbert16.Sheet

variable {P E T Y A B C : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
variable {F : P × E → E} {s : P → E} {U : Set P} {W : Set (P × E)}
  {h : T → Y} {L : Sheet U W F s} {V : Set T} {π : P × E →L[ℝ] T}
  {f : P → A} {q : B →L[ℝ] P} {g : B → C}

/-- Independent functions and effective arguments for the sheet
equations and any finite collection of outputs of interest. -/
structure Formula (L : Sheet U W F s) (π : P × E →L[ℝ] T) (h : T → Y)
    (V : Set T) (f : P → A) : Prop where
  openSet : IsOpen W
  maps : MapsTo π W V
  analytic : AnalyticOnNhd ℝ h V
  equation : ∃ K, JetPoly h π K ∧ EqOn K F W
  output : ∃ H : Space P E → A, JetPoly h (π.comp (ContinuousLinearMap.fst ℝ _ _)) H ∧
    ∀ p ∈ U, H (lift F s p) = f p

namespace Formula
variable (D : L.Formula π h V f)

include D in
/-- Agreement on the sheet and local equivalence of solution sets
in the enlarged space. No global uniqueness is needed. -/
theorem release (hg : JetPoly f q g) :
    ∃ H : Ambient B P E → C × Space P E, JetPoly h (π.comp project) H ∧
      (∀ x, q x ∈ U → H (x,lift F s (q x)) = (g x,0)) ∧
      ∀ x, q x ∈ U → ∀ᶠ w in 𝓝 (x,lift F s (q x)),
        H w = 0 → q w.1 ∈ U ∧ g w.1 = 0 ∧ w.2 = lift F s (q w.1) := by
  obtain ⟨K,hK,he⟩ := D.equation
  obtain ⟨N,hN,hN'⟩ := D.output
  have hL := L.differential.replace D.openSet D.maps D.analytic hK he
  obtain ⟨G,hG,hG'⟩ := hL.release hN hN' hg
  obtain ⟨R,hR,hR'⟩ := (polynomial (F := F) (q := q)).replace D.openSet D.maps D.analytic hK he
  refine ⟨fun w => (G w,R w),hG.pair hR,fun x hx => ?_,fun x hx => ?_⟩
  · exact Prod.ext (hG' _ hx) ((hR' (L.graph _ hx)).trans (L.residual_lift hx))
  have hu : ∀ᶠ w in 𝓝 (x,lift F s (q x)), project w ∈ W :=
    (D.openSet.preimage project.continuous).eventually_mem (L.graph _ hx)
  filter_upwards [hu,L.residual_unique hx] with w hw hv hzero
  have h₁ : G w = 0 := congrArg Prod.fst hzero
  have h₂ : R w = 0 := congrArg Prod.snd hzero
  rw [hR' hw] at h₂
  obtain ⟨hmem,he⟩ := hv h₂
  exact ⟨hmem,by rw [← hG' _ hmem,← he]; exact h₁,he⟩

include D in
theorem lift_isolated (hg : JetPoly f q g) :
    ∃ H : Ambient B P E → C × Space P E, JetPoly h (π.comp project) H ∧
      ∀ x, q x ∈ U → x ∈ isolatedZeros g → (x,lift F s (q x)) ∈ isolatedZeros H := by
  obtain ⟨H,hH,hv,he⟩ := D.release hg
  refine ⟨H,hH,fun x hx hi => ?_⟩
  refine Continuation.lift_isolated continuousAt_fst ?_ ?_ hi
  · simp [hv _ hx,hi.1]
  filter_upwards [he x hx] with w hw hh
  obtain ⟨_,h₁,h₂⟩ := hw hh
  exact ⟨h₁,fun h => Prod.ext h (h₂.trans (congrArg (fun b => lift F s (q b)) h))⟩

/-- Inheritance of finiteness from the basic independent arguments.
No lower bound on an implicit Jacobian determinant is used. -/
theorem finite {R : Domain T} (J : JetDomain R h) (D : L.Formula π h R.U f)
    (hg : JetPoly f q g) : (q ⁻¹' U ∩ isolatedZeros g).Finite := by
  obtain ⟨H,hH,he⟩ := D.lift_isolated hg
  refine ((J.isolated_finite hH).image Prod.fst).subset ?_
  rintro x ⟨hx,hi⟩
  exact ⟨(x,lift F s (q x)),⟨D.maps (L.graph _ hx),he x hx hi⟩,rfl⟩

/-- The output can itself be used in further exponential,
logarithmic and implicit steps. -/
theorem jetDomain {R : Domain T} (J : JetDomain R h) (D : L.Formula π h R.U f)
    (S : Domain P) (hs : S.U ⊆ U) (ha : AnalyticOnNhd ℝ f S.U)
    (hm : ∀ i, RationalJet f (ContinuousLinearMap.id ℝ _) S.U (S.g i)) :
    JetDomain S f := by
  refine ⟨ha,hm,?_⟩
  intro B C _ _ _ _ _ _ q g hg
  exact (D.finite J hg).subset fun x hx =>
    ⟨hs hx.1,regular_isolated (hg.analytic ha x hx.1) hx.2⟩

end Formula
end Hilbert16.Sheet

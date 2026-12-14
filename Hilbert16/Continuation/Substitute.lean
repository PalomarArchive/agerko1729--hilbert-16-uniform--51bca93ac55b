module

public import Hilbert16.Continuation.Differential

@[expose] public section

/-! # Substitution without denominators in an open set -/

noncomputable section
open Filter Function Set Topology
namespace Hilbert16

variable {P X Y Z A B : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
variable {π : P →L[ℝ] X} {h : X → Y} {W : Set X} {U : Set P}
  {F f : P → A} {q : Z →L[ℝ] P} {g : Z → B}

/-- Equality of initial functions on an open set gives agreement
also after taking any independent-argument jets. -/
theorem JetPoly.replace (hg : JetPoly f q g) (ho : IsOpen U) (hm : MapsTo π U W)
    (ha : AnalyticOnNhd ℝ h W) (hF : JetPoly h π F) (he : EqOn F f U) :
    ∃ G : Z → B, JetPoly h (π.comp q) G ∧ EqOn G g (q ⁻¹' U) := by
  have L : DifferentialLift U id π h W :=
    ⟨ho,hm,ha,_,JetPoly.const (ContinuousLinearMap.id ℝ P),fun _ _ => hasFDerivAt_id _⟩
  obtain ⟨K,hK,hK'⟩ := L.release hF he hg
  let Q := (ContinuousLinearMap.id ℝ Z).prod q
  exact ⟨K ∘ Q,hK.pull Q,fun z hz => hK' z hz⟩

theorem DifferentialLift.replace {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] {V : Set D} {φ : D → Z} (L : DifferentialLift V φ q f U)
    (ho : IsOpen U) (hm : MapsTo π U W) (ha : AnalyticOnNhd ℝ h W)
    (hF : JetPoly h π F) (he : EqOn F f U) : DifferentialLift V φ (π.comp q) h W := by
  obtain ⟨d,hd,hd'⟩ := L.derivative
  obtain ⟨e,he,he'⟩ := hd.replace ho hm ha hF he
  refine ⟨L.openSet,fun p hp => hm (L.maps p hp),ha,e,he,fun p hp => ?_⟩
  rw [he' (L.maps p hp)]
  exact hd' p hp

end Hilbert16

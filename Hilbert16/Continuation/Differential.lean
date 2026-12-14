module

public import Hilbert16.Jet

@[expose] public section

/-!
# Derivatives through independent graph coordinates (§§3.18, 7.9, 13.34)

If the differential of a graph parametrization is a polynomial
in jets at independent arguments, each fixed higher derivative
has such a polynomial too. Equality is required only on the graph.
-/

noncomputable section
open Filter Function Set Topology
namespace Hilbert16

variable {P X Y Z A B C : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
variable {h : X → Y} {π : Z →L[ℝ] X}

theorem JetPoly.clmProd {f : Z → B →L[ℝ] C} {g : Z → B →L[ℝ] A}
    (hf : JetPoly h π f) (hg : JetPoly h π g) : JetPoly h π (fun x => (f x).prod (g x)) := by
  let i := ContinuousLinearMap.inl ℝ C A
  let j := ContinuousLinearMap.inr ℝ C A
  have he : (fun x => (f x).prod (g x)) = fun x => i.comp (f x) + j.comp (g x) := by
    funext x
    ext u <;> simp [i,j]
  rw [he]
  exact ((JetPoly.const i).clmComp hf).add ((JetPoly.const j).clmComp hg)

/-- Differential of a parametrized graph on an open parameter set. -/
structure DifferentialLift (U : Set P) (φ : P → Z) (π : Z →L[ℝ] X) (h : X → Y)
    (W : Set X) : Prop where
  openSet : IsOpen U
  maps : ∀ p ∈ U, π (φ p) ∈ W
  analytic : AnalyticOnNhd ℝ h W
  derivative : ∃ d : Z → P →L[ℝ] Z, JetPoly h π d ∧ ∀ p ∈ U, HasFDerivAt φ (d (φ p)) p

namespace DifferentialLift
variable {U : Set P} {W : Set X} {φ : P → Z} (L : DifferentialLift U φ π h W)
  {f : P → A} {F : Z → A}

include L in
theorem jet (hF : JetPoly h π F) (he : ∀ p ∈ U, F (φ p) = f p)
    {g : P → B} (hg : Jet f g) :
    ∃ G : Z → B, JetPoly h π G ∧ ∀ p ∈ U, G (φ p) = g p := by
  obtain ⟨d,hd,hd'⟩ := L.derivative
  induction hg with
  | base => exact ⟨F,hF,he⟩
  | @next T _ _ _ j hj ih =>
    obtain ⟨G,hG,he⟩ := ih
    obtain ⟨D,hD,hD'⟩ := hG.derivative L.analytic
    refine ⟨_,hD.clmComp hd,fun p hp => ?_⟩
    have h := (hD' _ (L.maps _ hp)).comp p (hd' _ hp)
    have he' : j =ᶠ[𝓝 p] G ∘ φ := (L.openSet.eventually_mem hp).mono fun x hx => (he _ hx).symm
    exact (h.congr_of_eventuallyEq he').fderiv.symm

include L in
/-- Extra independent coordinates (including free graph multipliers)
remain free after releasing the arguments. -/
theorem release (hF : JetPoly h π F) (he : ∀ p ∈ U, F (φ p) = f p)
    {q : C →L[ℝ] P} {g : C → B} (hg : JetPoly f q g) :
    ∃ G : C × Z → B, JetPoly h (π.comp (ContinuousLinearMap.snd ℝ C Z)) G ∧
      ∀ x, q x ∈ U → G (x,φ (q x)) = g x := by
  induction hg with
  | leaf hj =>
    obtain ⟨R,hR,hR'⟩ := L.jet hF he hj
    exact ⟨_,hR.pull _, fun x hx => hR' _ hx⟩
  | const a => exact ⟨_,.const a,fun _ _ => rfl⟩
  | var => exact ⟨_,JetPoly.linear (ContinuousLinearMap.fst ℝ C Z) .var,fun _ _ => rfl⟩
  | add _ _ ih ih' =>
    obtain ⟨R,hR,hR'⟩ := ih
    obtain ⟨S,hS,hS'⟩ := ih'
    exact ⟨_,hR.add hS,fun x hx => congrArg₂ (· + ·) (hR' x hx) (hS' x hx)⟩
  | linear u _ ih =>
    obtain ⟨R,hR,hR'⟩ := ih
    exact ⟨_,hR.linear u,fun x hx => congrArg u (hR' x hx)⟩
  | bilin u _ _ ih ih' =>
    obtain ⟨R,hR,hR'⟩ := ih
    obtain ⟨S,hS,hS'⟩ := ih'
    exact ⟨_,hR.bilin u hS,fun x hx => congrArg₂ (fun a b => u a b) (hR' x hx) (hS' x hx)⟩

end DifferentialLift
end Hilbert16

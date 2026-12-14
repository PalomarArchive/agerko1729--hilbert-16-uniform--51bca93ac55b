module

public import Hilbert16.Implicit.Graph
public import Hilbert16.Dbar

@[expose] public section

/-!
# Wirtinger identity and defect jets of an implicit root (§6.30(i))

Commuting the real differential with the two complex structures
gives the defect. The linear system is solved using the inverse
of the full *real* state Jacobian.
-/

noncomputable section
open Function Filter Topology
namespace Hilbert16.Implicit

variable {ι : Type*}
variable {P E : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {l : Filter ι} {U : ι → ℝ} {a : ℝ} {x : ι → P} {k : ℕ}
  {s : P → E} {K : P × E → E} {p : P}

def comm (I : P →L[ℝ] P) (J : E →L[ℝ] E) (d : P →L[ℝ] E) := d.comp I - J.comp d

/-- The one-dimensional operator is −2i ∂/∂z̄. -/
theorem comm_one (f : ℂ → ℂ) (z : ℂ) :
    let I := ContinuousLinearMap.mul ℝ ℂ Complex.I
    comm I I (fderiv ℝ f z) 1 = -2 * Complex.I * CauchyGreen.dbar f z := by
  change fderiv ℝ f z (Complex.I*1) - Complex.I * fderiv ℝ f z 1 = _
  rw [mul_one,CauchyGreen.dbar]
  linear_combination (fderiv ℝ f z Complex.I) * Complex.I_mul_I

theorem RegularAt.wirtinger (H : RegularAt K s p) (I : P →L[ℝ] P) (J : E →L[ℝ] E) :
    comm I J (fderiv ℝ s p) = -(Ring.inverse (ds K (p,s p))).comp
      (comm I J (dp K (p,s p)) + (comm J J (ds K (p,s p))).comp (fderiv ℝ s p)) := by
  let B := dp K (p,s p)
  let A := ds K (p,s p)
  let D := fderiv ℝ s p
  have h (v : P) : A (D v) = -B v := eq_neg_of_add_eq_zero_right (H.equation v)
  have hinv (w : E) : Ring.inverse A (A w) = w :=
    congrArg (fun C : E →L[ℝ] E => C w) (Ring.inverse_mul_cancel _ H.invertible)
  ext v
  change D (I v) - J (D v) =
    -Ring.inverse A (B (I v) - J (B v) + (A (J (D v)) - J (A (D v))))
  rw [← hinv (D (I v) - J (D v)),← map_neg (Ring.inverse A),map_sub A,h,h,map_neg J]
  congr 1
  abel

/-- Estimates of the independent Jacobian and both of its Wirtinger
defects generate the defect estimates for every requested jet of the
root. The hypotheses are evaluated only on the selected graph. -/
theorem defect_jets [CompleteSpace E] (hU : Tendsto U l atTop)
    (hs : RegularAlong l U x K s) (h₀ : Rate l U 0 (s ∘ x))
    (I : P →L[ℝ] P) (J : E →L[ℝ] E)
    (hK : Jets l U a (graph s ∘ x) (graph s ∘ x) k (fderiv ℝ K) (fderiv ℝ K))
    (hP : Jets l U a (graph s ∘ x) (graph s ∘ x) k (comm I J ∘ dp K) (fun _ => 0))
    (hE : Jets l U a (graph s ∘ x) (graph s ∘ x) k (comm J J ∘ ds K) (fun _ => 0)) :
    Jets l U a x x k (comm I J ∘ fderiv ℝ s) (fun _ => 0) := by
  have h := Jets.implicit hU hs hs (Compared.same h₀) hK
  have hd := (hK.graph h.lower hU).clmComp (Jets.const hU (ContinuousLinearMap.inr ℝ P E)) hU
  have hi := hd.inverse hU hs.unit hs.unit hs.loss hs.loss
  have hp := hP.graph h.lower hU
  have he := (hE.graph h.lower hU).clmComp h.2.2.2 hU
  have hh := (hi.clmComp (hp.add he hU) hU).neg hU
  refine hh.congr ?_ ?_
  · exact hs.regular.mono fun _ hi => hi.mono fun p hp => (hp.wirtinger I J).symm
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun p => by simp

end Hilbert16.Implicit

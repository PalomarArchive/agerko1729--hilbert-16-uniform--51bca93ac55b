module

public import Hilbert16.Interior.LinkTwinShort

@[expose] public section

/-! # Certified transmission of cut amplitudes at two rates -/

noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Twin
open Dulac TwoClock
variable {N : ℕ} {z : ℕ → Fin N → ℝ} {C : Elimination.Flagged z}
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {q : (Fin N → ℝ) →L[ℝ] X}

theorem cut_values {k : ℕ} (E : Rates k) (h : ∀ i, 0 ≤ E.α i) {a : X → Amplitudes k}
    (v : X →L[ℝ] ℝ) (T : Bridge.Clock C (v ∘ q ∘ C.back)) {b : X → ℝ} (hb : Step C q b)
    {u d : ℝ} (h₀ : u ∈ Time) (h₁ : u+d ∈ Time) (ha : ∀ i, Step C q (fun x => a x i)) :
    Packet C q (Transfer.RealForm.scalar.pi (Fin k)) (fun x => E.cut (a x) (v x,b x) u d) := by
  apply Packet.pi
  intro i
  let t := if E.left i then u else u+d
  have ht : 0 ≤ side (E.left i) t := by
    cases he : E.left i <;> simp [side,t,he,h₀.1,h₁.2]
  let c := side (E.left i) t
  have he := transmission (q := q) v T (mul_nonneg (h i) ht)
  have hh := hb.packet.map (U := fun x => Real.exp ((-E.β i*c)*x))
    (fun _ => (analyticAt_const.mul analyticAt_id).rexp')
  refine ((ha i).mul (he.mul hh)).congr (Eventually.of_forall fun w => ?_)
  let x := arg C q w
  change _*(Real.exp (-(E.α i*c*v x))*Real.exp ((-E.β i*c)*b x)) =
    _*Real.exp (-(1*(E.α i*v x+E.β i*b x))*c)
  rw [← Real.exp_add]
  congr 2
  ring

end Hilbert16.Interior.Links.Twin


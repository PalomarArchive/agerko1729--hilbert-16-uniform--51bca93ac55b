module

public import Hilbert16.Implicit.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Mul

@[expose] public section

/-!
# Comparison of inverse Jacobians through finite order

Only the norms of the two inverses need to be estimated
separately. All higher estimates come from differentiating the
inverse in a possibly noncommutative Banach algebra.
-/

noncomputable section
open Function Filter Topology
namespace Hilbert16.Implicit

variable {ι : Type*} {R : Type} [NormedRing R]
  {l : Filter ι} {U : ι → ℝ} {a : ℝ} {u v : ι → R}

theorem Compared.inverse (h : Compared l U a u v) (hu : ∀ᶠ i in l, IsUnit (u i))
    (hv : ∀ᶠ i in l, IsUnit (v i)) (hu' : Rate l U 0 (Ring.inverse ∘ u))
    (hv' : Rate l U 0 (Ring.inverse ∘ v)) :
    Compared l U a (Ring.inverse ∘ u) (Ring.inverse ∘ v) := by
  have he : Rate l U a (fun i => v i - u i) := by
    simpa only [neg_sub] using h.diff.neg
  let t := fun i => Ring.inverse (u i) * (v i - u i)
  have h₁ := hu'.product (v := t) he (Eventually.of_forall fun i => norm_mul_le _ _)
  have h₂ := h₁.product (v := fun i => t i * Ring.inverse (v i)) hv' (Eventually.of_forall fun i => norm_mul_le _ _)
  rw [zero_add,add_zero] at h₂
  refine ⟨hu',hv',h₂.congr ?_⟩
  filter_upwards [hu,hv] with i hi hj
  exact (Ring.inverse_sub_inverse (iff_of_true hi hj)).symm

variable [NormedAlgebra ℝ R] [CompleteSpace R]
variable {X : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {x y : ι → X} {k : ℕ} {f g : X → R}

private theorem inverse_derivative (hf : NearDiff l x f) (hu : ∀ᶠ i in l, IsUnit (f (x i))) :
    ∀ᶠ i in l, ∀ᶠ z in 𝓝 (x i),
      HasFDerivAt (Ring.inverse ∘ f)
        ((-ContinuousLinearMap.mulLeftRight ℝ R (Ring.inverse (f z)) (Ring.inverse (f z))).comp
          (fderiv ℝ f z)) z := by
  filter_upwards [hf,hu] with i hi hu
  have hc : ContinuousAt f (x i) := hi.self_of_nhds.continuousAt
  filter_upwards [hi,hc.eventually (Units.isOpen.eventually_mem hu)] with z hd hunit
  have hj : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ R (Ring.inverse (f z)) (Ring.inverse (f z))) (f z) := by
    obtain ⟨v,hv⟩ := hunit
    rw [← hv,Ring.inverse_unit]
    exact hasFDerivAt_ringInverse v
  exact hj.comp z hd.hasFDerivAt

theorem Jets.inverse (h : Jets l U a x y k f g) (hU : Tendsto U l atTop)
    (hu : ∀ᶠ i in l, IsUnit (f (x i))) (hv : ∀ᶠ i in l, IsUnit (g (y i)))
    (hu' : Rate l U 0 (Ring.inverse ∘ f ∘ x)) (hv' : Rate l U 0 (Ring.inverse ∘ g ∘ y)) :
    Jets l U a x y k (Ring.inverse ∘ f) (Ring.inverse ∘ g) := by
  induction k with
  | zero => exact h.value.inverse hu hv hu' hv'
  | succ k ih =>
    have hi := ih h.lower
    have hm := (hi.bilin hi hU (ContinuousLinearMap.mulLeftRight ℝ R)).neg hU
    exact construct hi.value (inverse_derivative h.2.1 hu) (inverse_derivative h.2.2.1 hv)
      (hm.clmComp h.2.2.2 hU)

end Hilbert16.Implicit

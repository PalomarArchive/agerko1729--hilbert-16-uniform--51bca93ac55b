module

public import Hilbert16.Flags.Germ
public import Hilbert16.Flags.Jacobian
public import Mathlib.Analysis.Calculus.ContDiff.Comp

@[expose] public section

/-!
# Detection of analytic coefficients by ordinary jets

A nonzero analytic germ is detected at the center after finitely
many derivatives. Repeated application of a single direction
suffices. The Jacobian test for the formal recursion is made
at the ordinary center.
-/

noncomputable section
open Filter Topology
namespace Hilbert16.Flags.AnalyticGerm
variable {𝕜 K E : Type*} [NontriviallyNormedField 𝕜] [NormedField K] [NormedAlgebra 𝕜 K]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {a : E}

theorem existsUnique_regularCorrection {n : ℕ} (S : Spectrum n)
    {I : Type*} [Fintype I] [DecidableEq I] (J : Matrix I I (AnalyticGerm 𝕜 K a))
    (B : I → List I → Series n (AnalyticGerm 𝕜 K a))
    (hJ : (J.map (value a)).det ≠ 0) (h : S.Regular B) :
    ∃! X : I → Series n (AnalyticGerm 𝕜 K a), (∀ i, S.Increment (X i)) ∧
      S.Equation J B X := by
  apply S.existsUnique_implicitRoot J B _ h
  rw [isUnit_iff,RingHom.map_det]
  exact hJ

variable [CompleteSpace K]

theorem value_iterate_diff (v : E) (k : ℕ) (f : E → K) (hf : AnalyticAt 𝕜 f a) :
    value a ((diff v)^[k] (of f hf)) = iteratedFDeriv 𝕜 k f a (fun _ => v) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply,diff_of,ih,iteratedFDeriv_succ_apply_right]
    let L := ContinuousLinearMap.apply 𝕜 K v
    change iteratedFDeriv 𝕜 k (L ∘ fderiv 𝕜 f) a _ = _
    rw [L.iteratedFDeriv_comp_left hf.fderiv.contDiffAt le_rfl]
    rfl

variable [CharZero 𝕜]

theorem zero_of_jets {x : AnalyticGerm 𝕜 K a}
    (h : ∀ (v : E) (k : ℕ), value a ((diff v)^[k] x) = 0) : x = 0 := by
  have H (v : E) (k : ℕ) : iteratedFDeriv 𝕜 k x.rep a (fun _ => v) = 0 := by
    rw [← value_iterate_diff v k x.rep x.analytic,of_rep,h]
  rw [← of_rep x,of_eq_zero]
  obtain ⟨p,r,hr⟩ := x.analytic
  filter_upwards [Metric.eball_mem_nhds a hr.r_pos] with y hy
  have hz : y-a ∈ Metric.eball 0 r := by
    simpa [Metric.mem_eball,edist_eq_enorm_sub] using hy
  have he := hr.hasSum_iteratedFDeriv hz
  simp only [H,smul_zero,add_sub_cancel] at he
  exact he.unique hasSum_zero

theorem exists_nonzero_jet {x : AnalyticGerm 𝕜 K a} (h : x ≠ 0) :
    ∃ (v : E) (k : ℕ), value a ((diff v)^[k] x) ≠ 0 := by
  by_contra! he
  exact h (zero_of_jets he)

end Hilbert16.Flags.AnalyticGerm

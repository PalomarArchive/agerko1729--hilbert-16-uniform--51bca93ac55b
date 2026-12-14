module

public import Hilbert16.Flags.IndexedEquation
public import Hilbert16.Reexpansion.Stability

@[expose] public section

/-! Positive-rate perturbations preserve nonsingularity even
for inverse Jacobians with subexponential growth. -/

noncomputable section
open Function Filter Topology
namespace Hilbert16.Implicit
variable {ι R : Type} {l : Filter ι} {D : Indexed.Budget l}
    [NormedRing R] [CompleteSpace R] {u v : ι → R}

theorem Compared.stability (h : Compared l D.U D.a u v) (ha : 0 < D.a)
    (hu : ∀ᶠ i in l,IsUnit (u i)) (hr : Rate l D.U 0 (Ring.inverse ∘ u)) :
    (∀ᶠ i in l,IsUnit (v i)) ∧ Compared l D.U D.a (Ring.inverse ∘ u) (Ring.inverse ∘ v) := by
  let t := fun i => Ring.inverse (u i) * (u i - v i)
  have ht : Rate l D.U (0+D.a) t := hr.product h.diff (.of_forall fun i => norm_mul_le _ _)
  have he := Real.tendsto_exp_atBot.comp (D.large.const_mul_atTop_of_neg (neg_neg_of_pos (half_pos ha)))
  have hz : Tendsto t l (𝓝 0) := squeeze_zero_norm' (ht (D.a/2) (by linarith)) he
  have hi := (hu.and (hz.norm.eventually_le_const (by simp : ‖(0:R)‖ < 1/2))).mono
    fun i hk => Reexpansion.stable_inverse hk.1 hk.2
  have hv := hi.mono fun _ h => h.1
  refine ⟨hv,h.inverse hu hv hr ?_⟩
  rw [← zero_add (0:ℝ)]
  exact (Rate.const D.large (2:ℝ)).product hr (hi.mono fun i hk => by
    change ‖Ring.inverse (v i)‖ ≤ ‖(2:ℝ)‖ * ‖Ring.inverse (u i)‖
    simpa using hk.2)

end Hilbert16.Implicit

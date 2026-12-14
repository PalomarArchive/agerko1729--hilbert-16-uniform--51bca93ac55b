module

public import Hilbert16.Insertion.First.Perturb
public import Hilbert16.Insertion.Plan.Horizontal

@[expose] public section

/-! A negligible perturbation of a square matrix preserves a power bound for its inverse. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {ι κ : Type*} {l : Filter ι} {k : Filter κ} {L : Floor l}
  {V E V' E' : Type} [NormedAddCommGroup V] [NormedAddCommGroup E]
  [NormedAddCommGroup V'] [NormedAddCommGroup E']
  {x y z : ι → V × E} {r : Filter V} {a : E}

variable [NormedSpace ℝ V] [NormedSpace ℝ E] [FiniteDimensional ℝ V] [FiniteDimensional ℝ E]
  {A B : ι → V →L[ℝ] E}

theorem Controls.square (h : Controls L A (fun _ => ContinuousLinearMap.id ℝ V))
    (hr : Module.finrank ℝ V = Module.finrank ℝ E) :
    ∃ J : ι → E →L[ℝ] V,L.Moderate J ∧ ∀ᶠ i in l,LeftInverse (J i) (A i) ∧ RightInverse (J i) (A i) := by
  classical
  let J := fun i => if h : Bijective (A i) then
    (LinearEquiv.ofBijective (A i).toLinearMap h).symm.toContinuousLinearEquiv.toContinuousLinearMap else 0
  have he : ∀ᶠ i in l,LeftInverse (J i) (A i) ∧ RightInverse (J i) (A i) := by
    filter_upwards [h.injective] with i hi
    have hb : Bijective (A i) := ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr
      (f:=(A i).toLinearMap)).mp hi⟩
    simp only [J,dite_eq_left hb]
    let e := LinearEquiv.ofBijective (A i).toLinearMap hb
    exact ⟨e.symm_apply_apply,e.apply_symm_apply⟩
  exact ⟨J,h.inverse (he.mono fun _ h => h.2),he⟩

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] in
theorem Controls.near (h : Controls L A (fun _ => ContinuousLinearMap.id ℝ V))
    (he : L.Negligible (fun i => B i - A i)) :
    Controls L B (fun _ => ContinuousLinearMap.id ℝ V) := by
  obtain ⟨n,_,hn⟩ := h.perturb
  apply hn B 1
  filter_upwards [he n] with i hi v
  rw [one_mul]
  have hv := ((B i - A i).le_opNorm v).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg v))
  change ‖B i v - A i v‖ ≤ _ at hv
  have hu := norm_sub_norm_le (A i v) (B i v)
  rw [norm_sub_rev] at hu
  linarith

end Hilbert16.Insertion

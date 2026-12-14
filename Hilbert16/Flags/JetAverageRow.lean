module

public import Hilbert16.Flags.JetAverage
public import Hilbert16.Flags.TreeAverage

@[expose] public section

/-! Ambient jet estimates for averaged tree rows, without
loss from the ordering of the scale and ordinary slots. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Transfer.Tree
open CompactJet
variable {n k : ℕ} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set F} [CompactSpace S] (M : C(S,ℂ) →L[ℂ] ℂ)
  {z : Point n E} {f g : Point n (E × F) → ℂ} {B : ℝ}
set_option maxHeartbeats 600000
local notation "σ" => LinearIsometryEquiv.prodAssoc ℝ (Fin (n+1) → ℂ) E F

omit [CompactSpace S] in
lemma turn_order (hf : ∀ t ∈ S,ContDiffAt ℝ k f (z.1,z.2,t)) :
    ∀ t ∈ S,ContDiffAt ℝ k (f ∘ σ) (z,t) := fun t ht =>
  (hf t ht).comp (z,t) (σ).toContinuousLinearEquiv.contDiff.contDiffAt

omit [CompactSpace S] in
lemma turn_norm (hf : ∀ t ∈ S,‖iteratedFDeriv ℝ k f (z.1,z.2,t)‖ ≤ B) :
    ∀ t ∈ S,‖iteratedFDeriv ℝ k (f ∘ σ) (z,t)‖ ≤ B := by
  intro t ht
  rw [LinearIsometryEquiv.norm_iteratedFDeriv_comp_right]
  exact hf t ht

theorem smooth_meanRow (hf : ∀ t ∈ S,ContDiffAt ℝ k f (z.1,z.2,t)) :
    ContDiffAt ℝ k (meanRow M f) z := smooth_mean_order M (turn_order hf)

theorem bound_meanRow (hf : ∀ t ∈ S,ContDiffAt ℝ k f (z.1,z.2,t))
    (hB : 0 ≤ B) (h : ∀ t ∈ S,‖iteratedFDeriv ℝ k f (z.1,z.2,t)‖ ≤ B) :
    ‖iteratedFDeriv ℝ k (meanRow M f) z‖ ≤ ‖M‖ * B := by
  have hh := bound_mean_order (a := z) M (turn_order hf) hB (turn_norm (z := z) h)
  rw [show (fun a => mean M (fun t => (f ∘ σ) (a,t))) = meanRow M f from rfl] at hh
  exact hh

theorem difference_meanRow (hf : ∀ t ∈ S,ContDiffAt ℝ k f (z.1,z.2,t))
    (hg : ∀ t ∈ S,ContDiffAt ℝ k g (z.1,z.2,t)) (hB : 0 ≤ B)
    (h : ∀ t ∈ S,‖iteratedFDeriv ℝ k (f-g) (z.1,z.2,t)‖ ≤ B) :
    ‖iteratedFDeriv ℝ k (meanRow M f - meanRow M g) z‖ ≤ ‖M‖ * B := by
  have hp := turn_norm (z := z) (f := f-g) h
  rw [show (f-g) ∘ σ = f ∘ σ - g ∘ σ from rfl] at hp
  have hh := difference_mean_order (a := z) M (turn_order hf) (turn_order hg) hB hp
  rw [show (fun a => mean M (fun t => (f ∘ σ) (a,t)) - mean M (fun t => (g ∘ σ) (a,t))) =
    meanRow M f - meanRow M g from rfl] at hh
  exact hh
end Hilbert16.Transfer.Tree

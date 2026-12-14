module

public import Hilbert16.Insertion.NormalizedJets

@[expose] public section

/-! At moving points full derivative comparisons give estimates
for the ordinary directional tests of the signed algebra. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Implicit Reexpansion
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ι : Type*} {l : Filter ι} {x : ι → V} {U : ι → ℝ} {f g : V → ℝ} {k : ℕ} {a b : ℝ}

theorem axial_diff {z : V} (hf : ∀ᶠ t in 𝓝 z, DifferentiableAt ℝ f t) (v : V) (k : ℕ) :
    axial f (k+1) v z = axial (Scales.diff f v) k v z := by
  let γ := fun t : ℝ => z + t • v
  have hd (t) : HasDerivAt γ v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add z
  have ht := (hd 0).continuousAt.tendsto
  rw [show γ 0 = z by simp [γ]] at ht
  have he : deriv (f ∘ γ) =ᶠ[𝓝 0] Scales.diff f v ∘ γ :=
    (ht.eventually hf).mono fun t h => (h.hasFDerivAt.comp_hasDerivAt t (hd t)).deriv
  change iteratedDeriv (k+1) (f ∘ γ) 0 = _
  rw [iteratedDeriv_succ']
  exact he.iteratedDeriv_eq k

theorem axial_gap {y : ι → V} (h : Implicit.Jets l U a x y k f g) (hu : Tendsto U l atTop) (v : V) :
    Rate l U a (fun i => axial f k v (x i) - axial g k v (y i)) := by
  induction k generalizing f g with
  | zero => simpa only [axial_zero,comp_apply] using h.value.diff
  | succ k ih =>
    have hd : Implicit.Jets l U a x y k (Scales.diff f v) (Scales.diff g v) :=
      h.2.2.2.linear hu (ContinuousLinearMap.apply ℝ ℝ v)
    refine (ih hd).congr ?_
    filter_upwards [h.2.1,h.2.2.1] with i hf hg
    rw [axial_diff hf,axial_diff hg]

variable {B : Box} {u : B.Scalar}
theorem sample_full (u : B.Scalar) (v : B.Y) (k i : ℕ) : B.sampleJet u k v i = axial u k (0,v) (B.atHit i) := by
  unfold Box.sampleJet axial Box.atHit
  congr 2
  funext z
  simp

theorem jet_decay {U : ℕ → ℝ} (hu : Tendsto U atTop atTop) (ha : 0 < a)
    (h : ∀ k, JetRate atTop U B.atHit 0 k a u) : B.JetZero u := by
  intro k v
  have he := rate_zero (axial_gap ((h k).jets ha.le) hu (0,v)) hu ha
  refine he.congr' (Eventually.of_forall fun i => ?_)
  rw [sample_full]
  simp [axial]

end Hilbert16.Insertion

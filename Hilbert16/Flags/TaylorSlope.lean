module

public import Hilbert16.Flags.TaylorTrackBound

@[expose] public section

/-! Coarse displacement before fixing a transition precision.
The first derivative along the joining segment has a flat
defect and stays close to the limiting regular derivative. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.TrialSegment
open Implicit
variable {ι : Type} {l : Filter ι} {U : ι → ℝ} (hu : Tendsto U l atTop) {a b : ℝ}
  {d : ι → ℂ} {f g : ι → ℝ → ℂ}


namespace TaylorTrack
variable {F : ℕ → ι → ℝ → ℂ} (h : TaylorTrack l U d F) {J : ℂ} (hJ : J ≠ 0)
  (ht : Tendsto (uncurry (F 1)) (zone l) (𝓝 J))
include h hJ ht hu

theorem displacement (he : Rate l U a (fun i => F 0 i 1 - F 0 i 0)) : Rate l U a d := by
  have hpos : 0 < ‖J‖ := norm_pos_iff.mpr hJ
  have hs : ∀ᶠ q in zone l, ‖F 1 q.1 q.2 - J‖ ≤ ‖J‖/2 := by
    have h' := (ht.sub_const J).norm
    rw [sub_self,norm_zero] at h'
    exact h'.eventually (eventually_le_nhds (half_pos hpos))
  intro r hr
  obtain ⟨s,hr',hs'⟩ := exists_between hr
  have he' := (Real.tendsto_exp_atTop.comp (hu.const_mul_atTop (sub_pos.mpr hr'))).eventually_ge_atTop (4/‖J‖)
  filter_upwards [eventually_prod_principal_iff.mp (h.smooth 0),eventually_prod_principal_iff.mp hs,
    eventually_prod_principal_iff.mp (h.defect 0 a s hs'),he s hs',he'] with i hi hs hd he hh
  let p := d i * J
  let g := fun t => F 0 i t - t • p
  have hg (t) (h : t ∈ Icc (0:ℝ) 1) : HasDerivAt g (deriv (F 0 i) t - p) t := by
    have q : HasDerivAt g (deriv (F 0 i) t - (1:ℝ) • p) t :=
       (hi t h).hasDerivAt.sub ((hasDerivAt_id' t).smul_const p)
    rwa [one_smul] at q
  have hb (t) (h : t ∈ Icc (0:ℝ) 1) : ‖deriv (F 0 i) t - p‖ ≤ Real.exp (-s*U i) + ‖d i‖ * (‖J‖/2) := by
    rw [show deriv (F 0 i) t - p = (deriv (F 0 i) t - d i * F 1 i t) + d i * (F 1 i t - J) by unfold p; ring]
    refine (norm_add_le _ _).trans (add_le_add (hd t h) ?_)
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hs t h) (norm_nonneg _)
  have hk := norm_image_sub_le_of_norm_deriv_le_segment' (fun t h => (hg t h).hasDerivWithinAt)
    (fun t h => hb t (Ico_subset_Icc_self h)) 1 (right_mem_Icc.mpr zero_le_one)
  simp only [g,one_smul,zero_smul,sub_zero,mul_one] at hk
  rw [sub_right_comm] at hk
  have hm : ‖d i‖ * ‖J‖ ≤ 4 * Real.exp (-s*U i) := by
    have hl := norm_sub_norm_le p (F 0 i 1 - F 0 i 0)
    rw [norm_sub_rev p,show ‖p‖ = ‖d i‖ * ‖J‖ from norm_mul _ _] at hl
    linarith
  calc
    ‖d i‖ ≤ 4 * Real.exp (-s*U i) / ‖J‖ := (le_div_iff₀ hpos).mpr hm
    _ = (4/‖J‖) * Real.exp (-s*U i) := by ring
    _ ≤ Real.exp ((s-r)*U i) * Real.exp (-s*U i) := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = Real.exp (-r*U i) := by rw [← Real.exp_add]; congr 1; ring

end TaylorTrack

end Hilbert16.Flags.TrialSegment

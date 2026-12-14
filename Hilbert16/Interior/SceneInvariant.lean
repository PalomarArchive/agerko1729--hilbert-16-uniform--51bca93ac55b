module

public import Hilbert16.Interior.SceneProfiles

@[expose] public section

/-! # Parameter-only representatives of resonant invariants -/

noncomputable section
open Set Filter Metric
open scoped Topology
namespace Hilbert16.Interior.Scene
open Diagonal

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {n : ℕ}
  {r : Fin n → ℚ} {l : ℚ} {b : Space Q n → ℝ} {p : Q} {a : Space Q n}

omit [NormedSpace ℝ Q] in
theorem profiles_between {δ s t u : ℝ} (h : u ∈ Icc s t)
    (hs : monomials r a s ∈ closedBall (p,0) δ) (ht : monomials r a t ∈ closedBall (p,0) δ) :
    monomials r a u ∈ closedBall (p,0) δ := by
  have hd := (dist_nonneg.trans (mem_closedBall.mp hs))
  simp only [mem_closedBall,Prod.dist_eq,monomials,dist_zero_right,max_le_iff,
    pi_norm_le_iff_of_nonneg hd,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)] at hs ht ⊢
  refine ⟨hs.1,fun i => ?_⟩
  rcases le_total 0 (r i:ℝ) with hi|hi
  · exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.2 hi))
      (abs_nonneg _)).trans (ht.2 i)
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h.1 hi))
    (abs_nonneg _)).trans (hs.2 i)

theorem invariant_at (D : Correction r l b p) : ∃ R : Space Q n → ℝ, ∀ᶠ w in 𝓝 (p,0),
    ∀ a t, monomials r a t = w → D.invariant 1 a t = R a := by
  classical
  obtain ⟨δ,hd,h⟩ := Metric.mem_nhds_iff.mp D.near
  let K := closedBall (p,(0:Amplitudes n)) (δ/2)
  have hK : ∀ w ∈ K, D.At w := fun _ hw => h (closedBall_subset_ball (half_lt_self hd) hw)
  have hh (a : Space Q n) {s t : ℝ} (hs : monomials r a s ∈ K) (ht : monomials r a t ∈ K) :
      D.invariant 1 a s = D.invariant 1 a t := by
    rcases lt_trichotomy s t with hl|rfl|hl
    · exact (D.constant hl (fun _ hu => hK _ (profiles_between hu hs ht)) 1 t (right_mem_Icc.mpr hl.le)).symm
    · rfl
    exact D.constant hl (fun _ hu => hK _ (profiles_between hu ht hs)) 1 s (right_mem_Icc.mpr hl.le)
  let t := fun a => Classical.epsilon (fun t => monomials r a t ∈ K)
  refine ⟨fun a => D.invariant 1 a (t a),?_⟩
  filter_upwards [closedBall_mem_nhds (p,(0:Amplitudes n)) (half_pos hd)] with w hw a s hs
  exact hh a (hs.symm ▸ hw) (Classical.epsilon_spec (show ∃ t, monomials r a t ∈ K from ⟨s,hs.symm ▸ hw⟩))

end Hilbert16.Interior.Scene


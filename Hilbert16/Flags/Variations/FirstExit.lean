module

public import Hilbert16.Flags.ArcLipschitz

@[expose] public section

/-! Local derivative control inside a range ball gives a
lower bound for the radius of a first exit. -/

noncomputable section
open Function Filter Set Topology Metric
namespace Hilbert16.Flags
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E} {z : ℂ} {C D r : ℝ}

theorem first_exit (hD : 0 < D) (hC : 0 ≤ C) (hz : ‖z‖ ≤ r)
    (hf : ∀ x,‖x‖ ≤ r → DifferentiableAt ℝ f x)
    (hb : ∀ x,‖x‖ ≤ r → ‖f x-f 0‖ ≤ D → ‖fderiv ℝ f x‖ ≤ C)
    (hs : C*‖z‖ < D) : ‖f z-f 0‖ < D := by
  by_contra! ht
  let g := fun s : ℝ => s • z
  let v := fun s : ℝ => ‖f (g s)-f 0‖
  have hn {s : ℝ} (h : s ∈ Icc 0 1) : ‖g s‖ ≤ ‖z‖ := by
    rw [show ‖g s‖=s*‖z‖ by simp [g,Real.norm_of_nonneg h.1]]
    exact mul_le_of_le_one_left (norm_nonneg _) h.2
  have hd {s : ℝ} (h : s ∈ Icc 0 1) : HasDerivAt (f ∘ g) (fderiv ℝ f (g s) z) s := by
    have hh : HasDerivAt g z s := by simpa only [one_smul] using (hasDerivAt_id' s).smul_const z
    exact (hf _ ((hn h).trans hz)).hasFDerivAt.comp_hasDerivAt _ hh
  have hv : ContinuousOn v (Icc 0 1) := fun _ h =>
    ((hd h).continuousAt.sub continuousAt_const).norm.continuousWithinAt
  have h₀ : v 0=0 := by simp [v,g]
  have h₁ : D ≤ v 1 := by simpa only [v,g,one_smul] using ht
  let S := Icc 0 1 ∩ v ⁻¹' {D}
  have hc : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hv.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc zero_le_one hv ⟨h₀.symm ▸ hD.le,h₁⟩
  obtain ⟨a,ha,hmin⟩ := hc.exists_isMinOn (show S.Nonempty from ⟨a,ha,he⟩) continuous_id.continuousOn
  have ha' : v a=D := ha.2
  have hsub : Icc 0 a ⊆ Icc 0 1 := Icc_subset_Icc le_rfl ha.1.2
  have hb' (s) (hs : s ∈ Icc 0 a) : v s ≤ D := by
    by_contra! ht
    obtain ⟨u,hu,he⟩ := intermediate_value_Icc hs.1
      (hv.mono (Icc_subset_Icc le_rfl (hsub hs).2)) ⟨h₀.symm ▸ hD.le,ht.le⟩
    have hm : a ≤ u := hmin ⟨⟨hu.1,hu.2.trans (hsub hs).2⟩,he⟩
    rw [le_antisymm hs.2 (hm.trans hu.2),ha'] at ht
    exact lt_irrefl _ ht
  have ho := (convex_Icc (0:ℝ) a).norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (hd (hsub ht)).differentiableAt) (C:=C*‖z‖) (fun t ht => by
      rw [(hd (hsub ht)).deriv]
      exact ((fderiv ℝ f (g t)).le_opNorm z).trans (mul_le_mul_of_nonneg_right
        (hb _ ((hn (hsub ht)).trans hz) (hb' t ht)) (norm_nonneg z)))
    (left_mem_Icc.mpr ha.1.1) (right_mem_Icc.mpr ha.1.1)
  simp only [comp_apply,show g 0=0 from zero_smul _ _,sub_zero,Real.norm_of_nonneg ha.1.1] at ho
  exact (ha'.ge.trans_lt (ho.trans_lt ((mul_le_of_le_one_right (mul_nonneg hC (norm_nonneg _)) ha.1.2).trans_lt hs))).false

end Hilbert16.Flags

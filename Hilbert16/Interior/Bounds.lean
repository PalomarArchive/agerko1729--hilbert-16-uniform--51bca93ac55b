module

public import Dulac.Flow.GermAlong

@[expose] public section

/-!
# Scalar state bounds and existence (Lemma 13.2)

This is the real, jointly analytic version on the unit time
interval. Truncate the field outside a fixed box to obtain a
solution, then compare against strict barriers on both sides.
The bounds below are on primitives, so the pointwise size of
the field need not be uniform in the parameters.
-/

namespace Hilbert16.Interior

open Dulac Filter Set Function
open scoped Topology NNReal

noncomputable section

abbrev Time := Icc (0:ℝ) 1
abbrev Strip (r : ℝ) := Time ×ˢ Icc (-r) r

private def clip (a b t : ℝ) := max a (min b t)
private theorem clip_mem {a b : ℝ} (h : a ≤ b) (t : ℝ) : clip a b t ∈ Icc a b :=
  ⟨le_max_left _ _,max_le h (min_le_left _ _)⟩
private theorem clip_self {a b t : ℝ} (h : t ∈ Icc a b) : clip a b t = t := by
  simp [clip,h.1,h.2]

private theorem clipped {F : Plane → ℝ} {r : ℝ} (hr : 0 < r)
    (ha : AnalyticOnNhd ℝ F (Strip r)) (u : ℝ) :
    ∃ z : ℝ → ℝ, z 0 = u ∧ ∀ t ∈ Time, HasDerivAt z (F (t,clip (-r) r (z t))) t := by
  let q := fun t x => (clip 0 1 t,clip (-r) r x)
  have hq (t x : ℝ) : q t x ∈ Strip r := ⟨clip_mem zero_le_one _,clip_mem (neg_le_self hr.le) _⟩
  have hs : IsCompact (Strip r) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨L,hL⟩ := hs.exists_bound_of_continuousOn ha.continuousOn
  have hL' : 0 ≤ L := (norm_nonneg _).trans (hL _ (hq 0 0))
  let M : ℝ≥0 := ⟨L,hL'⟩
  have hlip : LocallyLipschitzOn (Strip r) F := by
    intro x hx
    obtain ⟨K,U,hU,hK⟩ := ((ha x hx).contDiffAt (n := 1)).exists_lipschitzOnWith
    exact ⟨K,U,nhdsWithin_le_nhds hU,hK⟩
  obtain ⟨K,hK⟩ := hlip.exists_lipschitzOnWith_of_compact hs
  let f := fun t x => F (q t x)
  let t₀ : Icc (-1:ℝ) 2 := ⟨0,by norm_num⟩
  have h : IsPicardLindelof f t₀ u (2*M) 0 M K := by
    refine ⟨fun t _ => ?_,fun x _ => ?_,fun t _ x _ => hL _ (hq _ _),?_⟩
    · have hc : LipschitzWith 1 (clip (-r) r) :=
        (LipschitzWith.id.const_min r).const_max (-r)
      apply LipschitzWith.lipschitzOnWith
      apply LipschitzWith.of_dist_le_mul
      intro x y
      apply (hK.dist_le_mul _ (hq t x) _ (hq t y)).trans
      have hd := hc.dist_le_mul x y
      simp only [NNReal.coe_one,one_mul] at hd
      exact mul_le_mul_of_nonneg_left (by simpa [q,Prod.dist_eq] using hd) K.coe_nonneg
    · have hc : Continuous (fun t => q t x) := by unfold q clip; fun_prop
      exact (ha.continuousOn.comp_continuous hc (fun t => hq t x)).continuousOn
    simp [t₀,mul_comm]
  obtain ⟨z,h₀,hd⟩ := h.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨z,h₀,fun t ht => ?_⟩
  have ht' : t ∈ Ioo (-1:ℝ) 2 := by constructor <;> linarith [ht.1,ht.2]
  have hh := (hd t (Ioo_subset_Icc_self ht')).hasDerivAt (Icc_mem_nhds ht'.1 ht'.2)
  simpa [f,q,clip_self ht] using hh

theorem solution_of_barrier {F : Plane → ℝ} {r u : ℝ} (hr : 0 < r)
    (ha : AnalyticOnNhd ℝ F (Strip r)) {b b' : ℝ → ℝ} (hu : |u| ≤ b 0)
    (hb : ∀ t ∈ Time, HasDerivAt b (b' t) t ∧ 0 ≤ b t ∧ b t < r)
    (h₁ : ∀ t ∈ Time, F (t,b t) < b' t)
    (h₂ : ∀ t ∈ Time, - F (t,-b t) < b' t) :
    ∃ z : ℝ → ℝ, z 0 = u ∧ ∀ t ∈ Time, HasDerivAt z (F (t,z t)) t ∧ |z t| ≤ b t := by
  obtain ⟨z,h₀,hd⟩ := clipped hr ha u
  have hplus (t) (ht : t ∈ Time) : b t ∈ Icc (-r) r :=
    ⟨(neg_neg_of_pos hr).le.trans (hb _ ht).2.1,(hb _ ht).2.2.le⟩
  have hminus (t) (ht : t ∈ Time) : -b t ∈ Icc (-r) r :=
    ⟨neg_le_neg (hplus _ ht).2,(neg_nonpos.mpr (hb _ ht).2.1).trans hr.le⟩
  have upper {f f' : ℝ → ℝ} (hf : ∀ t ∈ Time, HasDerivAt f (f' t) t)
      (hinit : f 0 ≤ b 0) (hineq : ∀ t ∈ Time, f t = b t → f' t < b' t) :
      ∀ t ∈ Time, f t ≤ b t :=
    fun _ ht => image_le_of_deriv_right_lt_deriv_boundary'
      (fun t h => (hf t h).continuousAt.continuousWithinAt)
      (fun t h => (hf t (Ico_subset_Icc_self h)).hasDerivWithinAt) hinit
      (fun t h => (hb t h).1.continuousAt.continuousWithinAt)
      (fun t h => (hb t (Ico_subset_Icc_self h)).1.hasDerivWithinAt)
      (fun t h => hineq t (Ico_subset_Icc_self h)) ht
  have hu' : |z 0| ≤ b 0 := by rwa [h₀]
  have hz := upper hd ((le_abs_self _).trans hu') (fun t ht he => by
    rw [he,clip_self (hplus _ ht)]
    exact h₁ _ ht)
  have hz' := upper (fun t ht => (hd t ht).neg) ((neg_le_abs _).trans hu') (fun t ht he => by
    rw [show z t = -b t by simpa using congrArg Neg.neg he,clip_self (hminus _ ht)]
    exact h₂ _ ht)
  refine ⟨z,h₀,fun t ht => ?_⟩
  have hv : |z t| ≤ b t := abs_le.mpr ⟨neg_le.mp (hz' _ ht),hz _ ht⟩
  have hm : z t ∈ Icc (-r) r := abs_le.mp (hv.trans (hb _ ht).2.2.le)
  exact ⟨by simpa only [clip_self hm] using hd t ht,hv⟩

end
end Hilbert16.Interior

module

public import Hilbert16.Realization.Regular
public import Hilbert16.Realization.Derivative

@[expose] public section

/-! Gluing a normalized inner branch to an incoming coefficient.
The latter need only be defined beyond the unit contour. -/

noncomputable section

namespace Hilbert16.Flags.Layout.TestPath

open Set Filter Topology Gluing

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  (D : L.TestPath a b A B U p drift) {i j : Fin (n+1)} {z : ℂ} {ε δ : ℝ}

open Expansion CauchyGreen

variable {G F : ℂ → ℂ}

lemma full (he : ε ∈ Ioc (0:ℝ) (1/4)) : ε ∈ Ioc (0:ℝ) 1 := ⟨he.1,he.2.trans (by norm_num)⟩

lemma small_parameters (he : 0 < ε) : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ ∈ Ioc 0 ε := by
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds he).filter_mono nhdsWithin_le_nhds]
    with δ hd hd' using ⟨hd,hd'.le⟩

def rim (i : Fin (n+1)) := D.zone (prev i) \ D.core i 1

def patch (i : Fin (n+1)) (ε : ℝ) (G F : ℂ → ℂ) :=
  glue (D.blend i ε) 0 G F

lemma patch_inner (h : D.blend i ε z = 1) : D.patch i ε G F z = G z := by
  simp [patch,glue,h]

lemma patch_outer (h : D.blend i ε z = 0) : D.patch i ε G F z = F z := glue_outer h

lemma blend_unit (he : ε ∈ Ioc (0:ℝ) (1/4)) (hu : -B < z.re) (hz : z ∈ D.core i 1) :
    D.blend i ε =ᶠ[𝓝 z] 1 := by
  obtain ⟨hs,hm⟩ := (D.core_iff ⟨one_pos,le_rfl⟩).mp hz
  exact D.blend_one (full he) hs hu (by linarith [he.2])

lemma patch_ray (he : ε ∈ Ioc (0:ℝ) (1/4)) :
    ∀ᶠ u : ℝ in atTop, D.patch i ε G F u = G u := by
  filter_upwards [eventually_gt_atTop (-B)] with u hu
  have hz := (D.core_iff ⟨one_pos,le_rfl⟩).mpr ⟨D.ray_sector i hu.le,D.ray_margin i hu.le⟩
  exact D.patch_inner (D.blend_unit he hu hz).eq_of_nhds

lemma collar_outside (hj : j ≤ i) (he : ε ∈ Ioc (0:ℝ) 1) (hd : δ ≤ ε/2)
    (hz : z ∈ L.goodCollar a b j δ) : z ∉ D.core i ε := by
  intro hh
  have hs := (D.core_iff he).mp hh
  have hm : ε ≤ D.margin j z := by
    rcases hj.eq_or_lt with rfl | hj
    · exact hs.2
    exact he.2.trans ((D.core_iff ⟨one_pos,le_rfl⟩).mp (D.core_nested hj hs.1)).2
  unfold margin at hm
  linarith [hz.2.2.2,he.1]

lemma collar_rim (hi : i ≠ 0) (he : ε ∈ Ioc (0:ℝ) (1/4)) :
    far (L.goodCollar a b i ε) ≤ far (D.rim i) := by
  have hv := (D.collar_zone i (full he)).trans (D.zone_nested (prev_lt hi))
  refine far_le ?_
  filter_upwards [far_mem _,(far_mem _).filter_mono hv] with z hz hv
  exact ⟨hv,D.collar_outside le_rfl ⟨one_pos,le_rfl⟩ (by linarith [he.2]) hz⟩

lemma patch_match (hj : j ≤ i) (he : ε ∈ Ioc (0:ℝ) 1) :
    ∀ᶠ δ in 𝓝[>] 0, D.patch i ε G F =ᶠ[far (L.goodCollar a b j δ)] F := by
  filter_upwards [small_parameters (half_pos he.1)] with δ hd
  filter_upwards [far_mem _] with z hz
  exact D.patch_outer (D.blend_zero he (D.collar_outside hj he hd.2 hz)).eq_of_nhds

lemma patch_at (he : ε ∈ Ioc (0:ℝ) (1/4)) (hg : D.Regular i (D.core i ε) G)
    (hf : D.Regular (prev i) (D.rim i) F) :
    ∀ᶠ z in far (D.zone (prev i)), JunctionAt (D.blend i ε) 0 G F z := by
  filter_upwards [far_mem _,far_on hg.smooth _,far_on hf.smooth _,(far_re _).eventually_gt_atTop (-B)]
    with z hz hg hf hu
  refine ⟨D.blend_smooth (full he) hu,?_,?_⟩
  · by_cases hm : z ∈ D.core i ε
    · exact .inr ⟨contDiffAt_const,hg hm⟩
    · exact .inl (D.blend_zero (full he) hm)
  by_cases hm : z ∈ D.core i 1
  · exact .inl (D.blend_unit he hu hm)
  · exact .inr (hf ⟨hz,hm⟩)

lemma patch_defect (hi : i ≠ 0) (he : ε ∈ Ioc (0:ℝ) (1/4))
    (hg : D.Regular i (D.core i ε) G) (hf : D.Regular (prev i) (D.rim i) F)
    (hs : Decays (far (L.goodCollar a b i ε)) (fun z => L.junctionWeight a b i z.re) (G-F)) :
    D.Listed (prev i) (D.zone (prev i)) (dbar (D.patch i ε G F)) := by
  let χ := D.blend i ε
  let V := D.zone (prev i)
  have h₁ : D.Listed (prev i) V (χ * dbar G) := by
    have hb := hg.defects.mul (G := χ) (le_refl 0) (Eventually.of_forall fun z => by
      simpa only [zero_mul,Real.exp_zero] using (D.blend_bounds i ε z).1)
    refine (hb.shift (full he) (prev_lt hi).le).extend (Eventually.of_forall fun z hz => ?_)
    have hh : χ z = 0 := (D.blend_zero (full he) hz).eq_of_nhds
    simp only [Pi.mul_apply,hh,zero_mul]
  have h₂ : D.Listed (prev i) V ((1-χ) * dbar F) := by
    have hb := hf.defects.mul (G := 1-χ) (le_refl 0) (Eventually.of_forall fun z => by
      simpa only [Pi.sub_apply,Pi.one_apply,zero_mul,Real.exp_zero] using (D.blend_bounds i ε z).2)
    refine hb.extend ?_
    filter_upwards [far_mem V,(far_re V).eventually_gt_atTop (-B)] with z hz hu hh
    have hm : z ∈ D.core i 1 := by by_contra h; exact hh ⟨hz,h⟩
    have ht : χ z = 1 := (D.blend_unit he hu hm).eq_of_nhds
    simp only [Pi.mul_apply,Pi.sub_apply,Pi.one_apply,ht,sub_self,zero_mul]
  have h₃ : D.Listed (prev i) V ((G-F) * dbar χ) := by
    let T : Gluing.Term ℂ := ⟨L.goodCollar a b i ε,fun z => L.junctionWeight a b i z.re⟩
    have ht : D.Shape (prev i) 1 V {T} := by
      filter_upwards [(far_re V).eventually_ge_atTop (-B)] with z hu t ht hz
      rw [Finset.mem_singleton] at ht
      subst t
      exact .junction i (prev_lt hi) ⟨hu,hz.1,hz.2.1⟩ (by unfold margin; linarith [hz.2.2.2,he.2])
    have hw := (ht.grows ⟨one_pos,le_rfl⟩) T (Finset.mem_singleton_self _)
    refine ⟨1,⟨one_pos,le_rfl⟩,{T},ht,Control.single hw ?_ ?_⟩
    · obtain ⟨c,hc,K,h⟩ := hs.mul_subexponential (D.blend_cost i (full he))
      exact ⟨c,hc,K,h.filter_mono (inf_le_inf_right _ inf_le_left)⟩
    filter_upwards [(far_re V).eventually_gt_atTop (-B)] with z hu hz
    rw [Pi.mul_apply,D.blend_active (full he) hu hz,mul_zero]
  refine ((h₁.add h₂).add h₃).congr ?_
  filter_upwards [D.patch_at he hg hf] with z hj
  have hz : dbar 0 z = 0 := dbar_eq_zero (differentiableAt_const _)
  unfold patch
  rw [hj.formula.2,hz]
  simp only [Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Pi.one_apply,Pi.zero_apply,Complex.exp_zero,mul_one,
    one_mul,mul_zero,add_zero,χ,mul_comm (dbar _ _)]

end Hilbert16.Flags.Layout.TestPath

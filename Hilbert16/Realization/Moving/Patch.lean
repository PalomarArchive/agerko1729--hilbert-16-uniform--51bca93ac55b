module

public import Hilbert16.Realization.Moving.Regular

@[expose] public section

/-! The isolation junction over a moving family. The smooth
cutoff uses one contour parameter throughout the family. -/

noncomputable section

namespace Hilbert16.Flags.Layout.TestPath
open Set Filter Topology
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  (D : L.TestPath a b A B U p drift) {i : Fin (n+1)} {z : ℂ} {ε δ : ℝ}

lemma triple_margin (he : ε ∈ Ioc (0:ℝ) (1/4)) : 3*ε ∈ Ioc (0:ℝ) 1 := by
  constructor <;> linarith [he.1,he.2]

lemma blend_fringe (he : ε ∈ Ioc (0:ℝ) (1/4)) (hu : -B < z.re) (hz : z ∈ D.core i (3*ε)) :
    D.blend i ε =ᶠ[𝓝 z] 1 := by
  obtain ⟨hs,hm⟩ := (D.core_iff (triple_margin he)).mp hz
  exact D.blend_one (full he) hs hu (by linarith [he.1])

lemma core_antitone (hd : δ ∈ Ioc (0:ℝ) 1) (he : ε ∈ Ioc (0:ℝ) 1) (h : ε ≤ δ) :
    D.core i δ ⊆ D.core i ε := by
  intro z hz
  obtain ⟨hs,hm⟩ := (D.core_iff hd).mp hz
  exact (D.core_iff he).mpr ⟨hs,h.trans hm⟩

end Hilbert16.Flags.Layout.TestPath

namespace Hilbert16.Flags.Layout.Moving

open Set Filter Topology Gluing

variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}

open Expansion CauchyGreen

def blend (i : Fin (n+1)) (ε : ℝ) (x : β × ℂ) := (T.D x.1).blend i ε x.2

def patch (i : Fin (n+1)) (ε : ℝ) (G F : β × ℂ → ℂ) (x : β × ℂ) :=
  (T.D x.1).patch i ε (sectionAt x.1 G) (sectionAt x.1 F) x.2

lemma patch_inner {x : β × ℂ} (h : T.blend i ε x = 1) : T.patch i ε G F x = G x :=
  (T.D x.1).patch_inner h

lemma patch_outer {x : β × ℂ} (h : T.blend i ε x = 0) : T.patch i ε G F x = F x :=
  (T.D x.1).patch_outer h

lemma patch_ray (he : ε ∈ Ioc (0:ℝ) (1/4)) (x : β) (u : ℝ) (hu : -B < u) :
    T.patch i ε G F (x,u) = G (x,u) := by
  let D := T.D x
  have hz := (D.core_iff ⟨one_pos,le_rfl⟩).mpr ⟨D.ray_sector i hu.le,D.ray_margin i hu.le⟩
  exact T.patch_inner (D.blend_unit he hu hz).eq_of_nhds

lemma patch_match (hj : j ≤ i) (he : ε ∈ Ioc (0:ℝ) 1) (k) :
    ∀ᶠ δ in 𝓝[>] 0, T.patch i ε G F =ᶠ[T.points k (T.collar j δ)] F := by
  filter_upwards [TestPath.small_parameters (half_pos he.1)] with δ hd
  filter_upwards [T.here _ _] with x hx
  let D := T.D x.1
  exact T.patch_outer (D.blend_zero he (D.collar_outside hj he hd.2 hx.1)).eq_of_nhds

lemma blend_cost (i k) (he : ε ∈ Ioc (0:ℝ) 1) :
    Subexponential (T.points k (T.collar i ε)) (T.V i) (delta (T.blend i ε)) := by
  have h := ((TestPath.ramp_smooth ε).continuous_deriv le_rfl).abs
  obtain ⟨R,hR⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 2)).bddAbove_image h.continuousOn
  let C := max 0 R * 3
  have hC : 0 ≤ C := by unfold C; positivity
  let O := T.collar i ε
  have h₁ := (T.val_large i k O).eventually (Defects.poly_exp C 6 one_pos)
  intro c hc
  have h₂ := (T.v_large i k O).eventually (Defects.poly_exp 1 1 hc)
  refine ⟨0,?_⟩
  filter_upwards [h₁,h₂,T.here _ _] with x h₁ h₂ hx
  simp only [one_mul,pow_one] at h₁ h₂
  simp only [neg_mul,sub_neg_eq_add,zero_add]
  let D := T.D x.1
  have hu := (T.back _ _).trans_le hx.2
  have hD : ‖delta (T.blend i ε) x‖ ≤ C * T.val i x ^ 4 := D.blend_deriv_of i he hR hx.1 hu
  refine hD.trans (le_trans ?_ h₂)
  unfold V junctionWeight
  rw [le_div_iff₀ (D.rate_pos _ hu.le)]
  calc
    _ ≤ C * T.val i x^4 * T.val i x^2 := mul_le_mul_of_nonneg_left ((D.logRate i).upper_sq hu.le) (by positivity)
    _ = C * T.val i x^6 := by ring
    _ ≤ _ := h₁

/-- A child needs regularity only outside the inner contour used in gluing. -/
def fringe (i : Fin (n+1)) (ε : ℝ) (x : β) := T.zone (prev i) x \ T.core i ε x

lemma fringe_mono (i k) (hd : δ ∈ Ioc (0:ℝ) 1) (he : ε ∈ Ioc (0:ℝ) 1) (h : ε ≤ δ) :
    T.points k (T.fringe i ε) ≤ T.points k (T.fringe i δ) :=
  T.points_le le_rfl ((T.here _ _).mono fun x hx => ⟨hx.1.1,fun hu => hx.1.2 ((T.D x.1).core_antitone hd he h hu)⟩)

lemma fringe_rim (i k) (he : ε ∈ Ioc (0:ℝ) 1) : T.points k (T.fringe i ε) ≤ T.points k (T.rim i) :=
  T.fringe_mono i k ⟨one_pos,le_rfl⟩ he he.2

lemma collar_fringe [m.NeBot] (hi : i ≠ 0) (k) (he : ε ∈ Ioc (0:ℝ) (1/4)) :
    T.points k (T.collar i ε) ≤ T.points k (T.fringe i (3*ε)) := by
  refine T.points_le le_rfl ?_
  filter_upwards [T.here _ _,(T.here _ _).filter_mono (T.collar_rim hi k he)] with x hx hu
  exact ⟨hu.1.1,(T.D x.1).collar_outside le_rfl (TestPath.triple_margin he) (by linarith [he.1]) hx.1⟩

lemma patch_at_fringe (he : ε ∈ Ioc (0:ℝ) (1/4)) (hg : T.Smooth k (T.core i ε) G) (hf : T.Smooth k (T.fringe i (3*ε)) F) :
    ∀ᶠ x in T.points k (T.zone (prev i)),
      JunctionAt ((T.D x.1).blend i ε) 0 (sectionAt x.1 G) (sectionAt x.1 F) x.2 := by
  filter_upwards [T.here _ _,T.points_on hg _,T.points_on hf _] with x hx hg hf
  let D := T.D x.1
  have hu := (T.back _ _).trans_le hx.2
  refine ⟨D.blend_smooth (TestPath.full he) hu,?_,?_⟩
  · by_cases hm : x.2 ∈ D.core i ε
    · exact .inr ⟨contDiffAt_const,hg hm⟩
    · exact .inl (D.blend_zero (TestPath.full he) hm)
  by_cases hm : x.2 ∈ D.core i (3*ε)
  · exact .inl (D.blend_fringe he hu hm)
  · exact .inr (hf ⟨hx.1,hm⟩)

lemma patch_costs_fringe [m.NeBot] (hi : i ≠ 0) (he : ε ∈ Ioc (0:ℝ) (1/4))
    (hg : T.Regular i k (T.core i ε) G) (hf : T.Smooth k (T.fringe i (3*ε)) F)
    (hd : T.Costs (prev i) k (T.fringe i (3*ε)) (delta F))
    (hs : Decays (T.points k (T.collar i ε)) (T.V i) (G-F)) :
    T.Costs (prev i) k (T.zone (prev i)) (delta (T.patch i ε G F)) := by
  let χ := T.blend i ε
  let Q := T.zone (prev i)
  have h₁ : T.Costs (prev i) k Q (χ * delta G) := by
    have hb := hg.costs.mul (F := χ) (Growth.one (Eventually.of_forall
      fun x => ((T.D x.1).blend_bounds i ε x.2).1))
    refine (hb.lower (TestPath.full he) (prev_lt hi).le).extend (Eventually.of_forall fun x hx => ?_)
    have h : χ x = 0 := ((T.D x.1).blend_zero (TestPath.full he) hx).eq_of_nhds
    simp [h]
  have h₂ : T.Costs (prev i) k Q ((1-χ) * delta F) := by
    have hb := hd.mul (F := 1-χ) (Growth.one (Eventually.of_forall
      fun x => ((T.D x.1).blend_bounds i ε x.2).2))
    refine hb.extend ?_
    filter_upwards [T.here _ _] with x hx hz
    have hm : x.2 ∈ (T.D x.1).core i (3*ε) := by by_contra h; exact hz ⟨hx.1,h⟩
    have h : χ x = 1 := ((T.D x.1).blend_fringe he ((T.back _ _).trans_le hx.2) hm).eq_of_nhds
    simp [h]
  have h₃ : T.Costs (prev i) k Q ((G-F) * delta χ) := by
    obtain ⟨c,hc,h⟩ := hs.mul_subexponential (T.blend_cost i k (TestPath.full he))
    have hh := h.absorb (T.v_large i k _) (half_lt_self hc)
    refine ⟨1,⟨one_pos,le_rfl⟩,c/2,half_pos hc,?_⟩
    filter_upwards [T.points_on hh _,T.here _ _] with x hh hx
    have hu := (T.back _ _).trans_le hx.2
    by_cases hz : x.2 ∈ T.collar i ε x.1
    · exact .inr ⟨_,.junction i (prev_lt hi) ⟨hu.le,hz.1,hz.2.1⟩
        (by unfold TestPath.margin; linarith [hz.2.2.2,he.2]),hh hz⟩
    have h : delta χ x = 0 := (T.D x.1).blend_active (TestPath.full he) hu hz
    exact .inl (by simp [h])
  refine ((h₁.add h₂).add h₃).congr ?_
  filter_upwards [T.patch_at_fringe he hg.smooth hf] with x hj
  have hz : dbar 0 x.2 = 0 := dbar_eq_zero (differentiableAt_const _)
  change _ = dbar (glue ((T.D x.1).blend i ε) 0 (sectionAt x.1 G) (sectionAt x.1 F)) x.2
  rw [hj.formula.2,hz]
  simp only [Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Pi.one_apply,Pi.zero_apply,Complex.exp_zero,mul_one,
    one_mul,mul_zero,add_zero,χ,blend,delta,sectionAt,mul_comm (dbar _ _)]
  rfl

lemma patch_at (he : ε ∈ Ioc (0:ℝ) (1/4)) (hg : T.Smooth k (T.core i ε) G) (hf : T.Smooth k (T.rim i) F) :
    ∀ᶠ x in T.points k (T.zone (prev i)),
      JunctionAt ((T.D x.1).blend i ε) 0 (sectionAt x.1 G) (sectionAt x.1 F) x.2 :=
  T.patch_at_fringe he hg (hf.filter_mono (T.fringe_rim _ _ (TestPath.triple_margin he)))

lemma patch_costs_of [m.NeBot] (hi : i ≠ 0) (he : ε ∈ Ioc (0:ℝ) (1/4))
    (hg : T.Regular i k (T.core i ε) G) (hf : T.Smooth k (T.rim i) F)
    (hd : T.Costs (prev i) k (T.rim i) (delta F))
    (hs : Decays (T.points k (T.collar i ε)) (T.V i) (G-F)) :
    T.Costs (prev i) k (T.zone (prev i)) (delta (T.patch i ε G F)) :=
  T.patch_costs_fringe hi he hg (hf.filter_mono (T.fringe_rim _ _ (TestPath.triple_margin he)))
    (hd.restrict (T.fringe_rim _ _ (TestPath.triple_margin he))) hs

lemma patch_costs [m.NeBot] (hi : i ≠ 0) (he : ε ∈ Ioc (0:ℝ) (1/4))
    (hg : T.Regular i k (T.core i ε) G) (hf : T.Regular (prev i) k (T.rim i) F)
    (hs : Decays (T.points k (T.collar i ε)) (T.V i) (G-F)) :
    T.Costs (prev i) k (T.zone (prev i)) (delta (T.patch i ε G F)) := by
  exact T.patch_costs_of hi he hg hf.smooth hf.costs hs

end Hilbert16.Flags.Layout.Moving

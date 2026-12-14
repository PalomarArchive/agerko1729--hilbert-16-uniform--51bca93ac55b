module

public import Hilbert16.Realization.Patch

@[expose] public section

/-! Growth after a junction. The side estimate uses the incoming
coefficient and the interior estimate uses the preceding level.
The maximum principle then lowers the growth scale. -/

noncomputable section

namespace Hilbert16.Flags.Layout.TestPath

open Set Filter Topology Gluing

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  (D : L.TestPath a b A B U p drift) {i j : Fin (n+1)} {z : ℂ} {ε δ : ℝ}

open Expansion CauchyGreen

variable {G F : ℂ → ℂ}

lemma two_exp (x : ℝ) : Real.exp x + Real.exp x ≤ Real.exp (x+1) := by
  rw [Real.exp_add]
  linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos x).le]

lemma patch_norm (i) (ε) (G F : ℂ → ℂ) (z : ℂ) :
    ‖D.patch i ε G F z‖ ≤ ‖G z‖ + ‖F z‖ := by
  unfold patch glue
  simp only [Pi.zero_apply,Complex.exp_zero,mul_one]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  have h := D.blend_bounds i ε z
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) h.1) (mul_le_of_le_one_left (norm_nonneg _) h.2)

lemma core_order (hj : j < i) (he : ε ∈ Ioc (0:ℝ) 1) (hd : 0 < δ) :
    ∀ᶠ z in far (D.core i ε), L.reScale a b j z ≤ δ * L.reScale a b i z := by
  filter_upwards [(D.order_cost hj he.1 hd).filter_mono (far_mono (D.core_sector i he)),far_mem _]
    with z h hz using h ((D.core_iff he).mp hz).2

lemma patch_growth (hi : i ≠ 0) (he : ε ∈ Ioc (0:ℝ) (1/4)) (hg : D.Growth i (D.core i ε) G)
    (hf : D.Growth (prev i) (D.rim i) F) : D.Growth i (D.core i ε) (D.patch i ε G F) := by
  obtain ⟨C,hc,K,hk,hG⟩ := hg
  obtain ⟨E,hE,N,hN,hF⟩ := hf
  have ht := (D.core_zone i (full he)).trans (D.zone_nested (prev_lt hi))
  refine ⟨C+E,by positivity,K+N+1,by positivity,?_⟩
  filter_upwards [far_mem _,(far_mem _).filter_mono ht,hG,far_on hF _,D.core_order (prev_lt hi) (full he) one_pos,
    (far_re _).eventually_gt_atTop (-B)] with z hz hv hg hf hh hu
  let X := L.reScale a b i z
  let Y := (C+E)*X+(K+N)
  have hx := D.nonneg (D.core_sector _ (full he) hz)
  have h₁ : ‖G z‖ ≤ Real.exp Y := hg.trans (Real.exp_le_exp.mpr (by
    unfold Y X; linarith [mul_nonneg hE hx]))
  rw [← add_assoc]
  refine le_trans ?_ (two_exp Y)
  by_cases h : z ∈ D.core i 1
  · rw [D.patch_inner (D.blend_unit he hu h).eq_of_nhds]
    exact h₁.trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  have h₂ : ‖F z‖ ≤ Real.exp Y := (hf ⟨hv,h⟩).trans (Real.exp_le_exp.mpr (by
    unfold Y X; linarith [mul_nonneg hc hx,mul_le_mul_of_nonneg_left hh hE]))
  exact (D.patch_norm _ _ _ _ _).trans (add_le_add h₁ h₂)

lemma junction_bounds (he : ε ∈ Ioc (0:ℝ) 1) {W : ℂ → ℂ}
    (hg : ∀ᶠ z in far (D.core i ε), ContDiffAt ℝ 1 G z)
    (hl : D.Listed j (D.core i ε) (dbar G)) (hG : D.Growth i (D.core i ε) G)
    (hw : ∀ z ∈ D.core i ε, DifferentiableAt ℂ W z ∧ 0 ≤ (W z).re)
    (hb : ∃ C ≥ 0, ∀ᶠ z in far (L.goodCollar a b i ε),
      |z.im| = L.innerLevel a b i B ε z.re → ‖G z‖ ≤ Real.exp ((W z).re + C)) :
    (D.band i).JunctionBounds G W W (-B) (L.innerLevel a b i B ε) := by
  refine ⟨hg,(far_mem _).mono hw,⟨0,le_rfl,Eventually.of_forall (by simp)⟩,hl.exponential,?_,?_⟩
  · rw [D.log]; exact hG
  obtain ⟨C,hc,hb⟩ := hb
  refine ⟨C,hc,?_⟩
  filter_upwards [far_on hb _,far_mem _] with z hb hz hh
  exact hb ((D.levels i he).edge _ hz hh) hh

def proxyPhase (i : Fin (n+1)) (t : ℝ) (z : ℂ) := (t:ℂ) * (D.band i).scale.func z

lemma phase_error (i t z) : |(D.proxyPhase i t z).re - (D.phase i t z).re| ≤ |t| := by
  have h := (D.band i).scale.re_error z
  change |((D.band i).scale.func z).re - (Complex.exp ((D.band i).f z)).re| ≤ _ at h
  rw [congrFun (D.log i) z] at h
  simp only [proxyPhase,phase,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,← mul_sub,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (h.trans (by linarith [(D.band i).δ_small]))

lemma phase_proxy_hol (t : ℝ) (hz : z ∈ D.zone i) : AnalyticAt ℂ (D.proxyPhase i t) z :=
  analyticAt_const.mul ((D.band i).scale.hol.analyticAt ((D.band i).innerOpen.mem_nhds ((D.band i).W_inner hz)))

/-- The coefficient's working band continues the normalized branch.
Only a single fixed junction parameter is used. -/
theorem patch_regular (hi : i ≠ 0) (he : ε ∈ Ioc (0:ℝ) (1/4))
    (hg : D.Regular i (D.core i ε) G) (hf : D.Regular (prev i) (D.rim i) F)
    (hs : Decays (far (L.goodCollar a b i ε)) (fun z => L.junctionWeight a b i z.re) (G-F)) :
    D.Regular (prev i) (D.zone (prev i)) (D.patch i ε G F) := by
  let g := D.patch i ε G F
  let V := D.zone (prev i)
  have ha : ∀ᶠ z in far V, ContDiffAt ℝ 1 g z := (D.patch_at he hg hf).mono fun _ hz => hz.formula.1
  have hd := D.patch_defect hi he hg hf hs
  refine ⟨ha,?_,hd⟩
  have hu := (D.core_zone i (full he)).trans (D.zone_nested (prev_lt hi))
  obtain ⟨C,hc,K,hk,hF⟩ := hf.growth
  let W := D.phase (prev i) C
  let V' := D.proxyPhase (prev i) C
  have hw : ∀ᶠ z in far (D.core i ε), DifferentiableAt ℂ V' z ∧ 0 ≤ (W z).re := by
    filter_upwards [(far_mem _).filter_mono hu] with z hz
    refine ⟨(D.phase_proxy_hol C hz).differentiableAt,?_⟩
    unfold W
    rw [D.phase_re]
    exact mul_nonneg hc (D.nonneg (D.zone_sector _ hz))
  have hb : ∀ᶠ z in far (L.goodCollar a b i ε),
      |z.im| = L.innerLevel a b i B ε z.re → ‖g z‖ ≤ Real.exp ((W z).re + K) := by
    filter_upwards [hF.filter_mono (D.collar_rim hi he),(far_re _).eventually_ge_atTop (-B)] with z hf hu hh
    unfold g W
    rw [D.patch_outer (D.blend_edge (full he) ⟨hu,hh.le⟩ hh),D.phase_re]
    exact hf
  have H : (D.band i).JunctionBounds g V' W (-B) (L.innerLevel a b i B ε) := by
    refine ⟨ha.filter_mono hu,hw,⟨|C|,abs_nonneg _,Eventually.of_forall (D.phase_error _ C)⟩,
      (hd.restrict hu).exponential,?_,⟨K,hk,?_⟩⟩
    · rw [D.log]
      exact D.patch_growth hi he hg.growth hf.growth
    filter_upwards [far_on hb _,far_mem _] with z hb hz hh
    exact hb ((D.levels i (full he)).edge _ hz hh) hh
  obtain ⟨R,hR⟩ := (D.innerBand i (full he)).propagate H
  refine ⟨C,hc,max K R,hk.trans (le_max_left _ _),?_⟩
  filter_upwards [far_on hR _,far_on hF _,far_mem _] with z hR hf hz
  by_cases hh : z ∈ D.core i ε
  · specialize hR hh
    unfold W at hR
    rw [D.phase_re] at hR
    exact hR.trans (Real.exp_le_exp.mpr (add_le_add_right (le_max_right _ _) _))
  have hn : z ∉ D.core i 1 := fun h => hh ((D.core_iff (full he)).mpr
    ⟨D.core_sector _ ⟨one_pos,le_rfl⟩ h,(full he).2.trans ((D.core_iff ⟨one_pos,le_rfl⟩).mp h).2⟩)
  rw [D.patch_outer (D.blend_zero (full he) hh).eq_of_nhds]
  exact (hf ⟨hz,hn⟩).trans (Real.exp_le_exp.mpr (add_le_add_right (le_max_left _ _) _))

end Hilbert16.Flags.Layout.TestPath

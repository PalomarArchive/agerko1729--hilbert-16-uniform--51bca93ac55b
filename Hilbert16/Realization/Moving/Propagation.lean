module

public import Hilbert16.Realization.Moving.Patch

@[expose] public section

/-! Uniform lowering of the growth scale. The unit bound for
the negative exponential divisor preserves the small envelope. -/

noncomputable section

namespace Hilbert16.Flags.Layout.Moving

open Set Filter Topology Gluing

variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}

open Expansion

variable [m.NeBot]

lemma patch_growth (hi : i ≠ 0) (he : ε ∈ Ioc (0:ℝ) (1/4)) (hg : T.Growth i k (T.core i ε) G)
    (hf : T.Growth (prev i) k (T.rim i) F) : T.Growth i k (T.core i ε) (T.patch i ε G F) := by
  obtain ⟨C,hc,K,hk,hG⟩ := hg
  obtain ⟨E,hE,N,hN,hF⟩ := hf
  have ht := T.nested (prev_lt hi) k (TestPath.full he)
  refine ⟨C+E,by positivity,K+N+1,by positivity,?_⟩
  filter_upwards [T.here _ _,(T.here _ _).filter_mono ht,hG,T.points_on hF _,
    T.core_order (prev_lt hi) (TestPath.full he) one_pos k] with x hz hv hg hf hh
  let D := T.D x.1
  let X := (T.Z i x).re
  let Y := (C+E)*X+(K+N)
  have hx : 0 ≤ X := D.nonneg (D.core_sector _ (TestPath.full he) hz.1)
  have h₁ : ‖G x‖ ≤ Real.exp Y := hg.trans (Real.exp_le_exp.mpr (by
    have h := mul_nonneg hE hx
    unfold X at h
    unfold Y X
    linarith))
  rw [← add_assoc]
  refine le_trans ?_ (TestPath.two_exp Y)
  by_cases h : x.2 ∈ D.core i 1
  · have heq : T.blend i ε x = 1 := (D.blend_unit he ((T.back _ _).trans_le hz.2) h).eq_of_nhds
    rw [T.patch_inner heq]
    exact h₁.trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  have h₂ : ‖F x‖ ≤ Real.exp Y := (hf ⟨hv.1,h⟩).trans (Real.exp_le_exp.mpr (by
    have h := mul_nonneg hc hx
    unfold X at h
    unfold Y X
    linarith [mul_le_mul_of_nonneg_left hh hE]))
  exact (D.patch_norm i ε (sectionAt _ G) (sectionAt _ F) _).trans (add_le_add h₁ h₂)

lemma propagate_before (hj : j < i) (he : ε ∈ Ioc (0:ℝ) 1) {C K : ℝ} (hc : 0 ≤ C) (hk : 0 ≤ K)
    (h : T.Estimate i k (T.core i ε) G)
    (hb : ∀ᶠ x in T.points k (T.edge i ε), ‖G x‖ ≤ Real.exp (C * (T.Z j x).re + K)) :
    ∀ᶠ x in m, ∀ z ∈ T.core i ε x, T.stage k x+9 ≤ z.re →
      ‖G (x,z)‖ ≤ Real.exp (C * (T.Z j (x,z)).re + (K+2*C+TestPath.shiftLoss B)) := by
  let Z := fun x : β × ℂ => (T.D x.1).proxyPhase j C x.2
  let W := fun x => Complex.exp (-Z x)
  have ht := (T.here k (T.zone j)).filter_mono (T.nested hj k he)
  have ha (x : β × ℂ) : |(Z x).re - C*(T.Z j x).re| ≤ C := by
    have h := (T.D x.1).phase_error j C x.2
    rw [TestPath.phase_re,abs_of_nonneg hc] at h
    exact h
  have hhol : ∀ᶠ x in T.points k (T.core i ε), AnalyticAt ℂ (sectionAt x.1 W) x.2 :=
    ht.mono fun x hx => ((T.D x.1).phase_proxy_hol C hx.1).neg.cexp
  have hw : ∀ᶠ x in T.points k (T.core i ε), ‖W x‖ ≤ Real.exp C := by
    filter_upwards [ht] with x hx
    have hh : 0 ≤ (T.Z j x).re := (T.D x.1).nonneg ((T.D x.1).zone_sector j hx.1)
    rw [show W x = Complex.exp (-Z x) from rfl,Complex.norm_exp,Complex.neg_re,Real.exp_le_exp]
    linarith [(abs_le.mp (ha x)).1,mul_nonneg hc hh]
  have hw' (x : β × ℂ) (t : ℝ) : ‖(W*G) x‖ ≤ Real.exp t ↔ ‖G x‖ ≤ Real.exp ((Z x).re+t) := by
    rw [Pi.mul_apply,norm_mul,show W x = Complex.exp (-Z x) from rfl,Complex.norm_exp,Complex.neg_re,Real.exp_neg,
      inv_mul_le_iff₀ (Real.exp_pos _),Real.exp_add]
  have hs := (h.multiply hhol hw).before he (add_nonneg hk hc) (hb.mono fun x hx =>
    (hw' x (K+C)).mpr (hx.trans (Real.exp_le_exp.mpr (by linarith [(abs_le.mp (ha x)).1]))))
  filter_upwards [hs] with x hx z hz hu
  exact ((hw' (x,z) _).mp (hx _ hz hu)).trans (Real.exp_le_exp.mpr (by linarith [(abs_le.mp (ha (x,z))).2]))

lemma propagate (hj : j < i) (he : ε ∈ Ioc (0:ℝ) 1) {C K : ℝ} (hc : 0 ≤ C) (hk : 0 ≤ K)
    (h : T.Estimate i k (T.core i ε) G)
    (hb : ∀ᶠ x in T.points k (T.edge i ε), ‖G x‖ ≤ Real.exp (C * (T.Z j x).re + K)) :
    ∀ᶠ x in T.points (k+1) (T.core i ε),
      ‖G x‖ ≤ Real.exp (C * (T.Z j x).re + (K+2*C+TestPath.shiftLoss B)) := by
  refine T.every.mpr ((T.propagate_before hj he hc hk h hb).mono fun x hx z hz hu => hx z hz ?_)
  rw [T.shift] at hu
  linarith

theorem patch_regular (hi : i ≠ 0) (he : ε ∈ Ioc (0:ℝ) (1/4))
    (hg : T.Regular i k (T.core i ε) G) (hf : T.Regular (prev i) k (T.rim i) F)
    (hs : Decays (T.points k (T.collar i ε)) (T.V i) (G-F)) :
    T.Regular (prev i) (k+1) (T.zone (prev i)) (T.patch i ε G F) := by
  let g := T.patch i ε G F
  let V := T.zone (prev i)
  have ha : T.Smooth k V g := (T.patch_at he hg.smooth hf.smooth).mono fun _ hz => hz.formula.1
  have hd := T.patch_costs hi he hg hf hs
  have hl := T.later (O := V) (Nat.le_succ k)
  refine ⟨ha.filter_mono hl,?_,hd.restrict hl⟩
  have hu := T.nested (prev_lt hi) k (TestPath.full he)
  obtain ⟨C,hc,K,hk,hF⟩ := hf.growth
  have hv := (T.edge_collar k i (TestPath.full he)).trans (T.collar_rim hi k he)
  have hb : ∀ᶠ x in T.points k (T.edge i ε), ‖g x‖ ≤ Real.exp (C * (T.Z (prev i) x).re + K) := by
    filter_upwards [hF.filter_mono hv,T.here _ _] with x hF hx
    have hh : T.blend i ε x = 0 := (T.D x.1).blend_edge (TestPath.full he) hx.1.1 hx.1.2
    unfold g
    rwa [T.patch_outer hh]
  have H : T.Estimate i k (T.core i ε) g := ⟨ha.filter_mono hu,T.patch_growth hi he hg.growth hf.growth,
    (hd.restrict hu).envelope⟩
  have hR := T.propagate (prev_lt hi) (TestPath.full he) hc hk H hb
  have hb := TestPath.shiftLoss_nonneg B
  refine ⟨C,hc,K+2*C+TestPath.shiftLoss B,by positivity,?_⟩
  filter_upwards [T.points_on hR _,(T.points_on hF V).filter_mono hl,T.here _ _] with x hR hf hx
  let D := T.D x.1
  by_cases hh : x.2 ∈ D.core i ε
  · exact hR hh
  have hn : x.2 ∉ D.core i 1 := fun h => hh ((D.core_iff (TestPath.full he)).mpr
    ⟨D.core_sector _ ⟨one_pos,le_rfl⟩ h,(TestPath.full he).2.trans ((D.core_iff ⟨one_pos,le_rfl⟩).mp h).2⟩)
  have hz : T.blend i ε x = 0 := (D.blend_zero (TestPath.full he) hh).eq_of_nhds
  rw [T.patch_outer hz]
  exact (hf ⟨hx.1,hn⟩).trans (Real.exp_le_exp.mpr (by linarith))

end Hilbert16.Flags.Layout.Moving

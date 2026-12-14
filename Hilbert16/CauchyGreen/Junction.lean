module

public import Hilbert16.CauchyGreen.Costs
public import Hilbert16.Maximum.Inner

@[expose] public section

/-! Normalization on the inner domain of a junction (§6.10). -/

noncomputable section

namespace Hilbert16.CauchyGreen

open Complex Set Filter Topology Maximum

lemma Band.log_error_scaled (P : Band) {z : ℂ} (hz : z ∈ P.O) :
    ‖P.ψ z - P.f z‖ ≤ 3 / 2 * P.δ * Real.exp (-(P.f z).re) := by
  refine (proxyLog_bound ((P.rel_small hz).trans (by norm_num))).trans ?_
  rw [norm_exp, div_eq_mul_inv ‖_‖, Real.exp_neg, mul_assoc]
  gcongr
  exact P.scale.small z

lemma Band.scale_escapes (P : Band) {Ω : Set ℂ} (hs : Ω ⊆ P.O)
    (he : Escapes Ω (Complex.exp ∘ P.f)) : Escapes Ω (Complex.exp ∘ P.ψ) := by
  intro t
  obtain ⟨R, hR⟩ := he (t + P.δ)
  refine ⟨R, fun z hz hr => ?_⟩
  rw [Function.comp_apply, P.exp_ψ (hs hz)]
  linarith [(abs_le.mp (P.scale.re_error z)).1, hR z hz hr]

lemma Band.inner_angle (P : Band) {a : ℝ} {z : ℂ} (hz : z ∈ P.O)
    (h : 2 * |a * z.im| + |(P.f z).im| + 3 / 2 * P.δ * Real.exp (-(P.f z).re) ≤ Real.pi / 2) :
    |a * z.im| ≤ (Real.pi / 2 - |(P.ψ z).im|) / 2 := by
  have he := (abs_im_le_norm _).trans (P.log_error_scaled hz)
  rw [sub_im] at he
  linarith [abs_sub_abs_le_abs_sub (P.ψ z).im (P.f z).im]

/-- W is the holomorphic divisor in exponential coordinates. At a terminal
junction one takes W = 0. Z is its uncorrected counterpart. -/
structure Band.Junction (P : Band) (G W Z : ℂ → ℂ) where
  Ω : Set ℂ
  ho : IsOpen Ω
  b : ℝ
  left : ∀ z ∈ Ω, b < z.re
  inner : closure Ω ⊆ P.D
  smooth : ContDiffOn ℝ 1 G Ω
  continuous : ContinuousOn G (closure Ω)
  divisor : DiffContOnCl ℂ W Ω
  ε : ℝ
  hε : 0 ≤ ε
  error : ∀ z ∈ closure Ω, |(W z).re - (Z z).re| ≤ ε
  lower : ∀ z ∈ Ω, -ε ≤ (W z).re
  E : Defects Ω G
  escape : Escapes Ω (Complex.exp ∘ P.f)
  a : ℝ
  ha : 0 < a
  angle : ∀ z ∈ closure Ω, 2 * |a * z.im| + |(P.f z).im| +
    3 / 2 * P.δ * Real.exp (-(P.f z).re) ≤ Real.pi / 2
  A : ℝ
  B : ℝ
  C : ℝ
  loss : ℝ
  X : ℝ
  hA : 0 ≤ A
  hB : 0 ≤ B
  hC : 0 ≤ C
  hloss : 0 ≤ loss
  growth : ∀ z ∈ Ω, ‖G z‖ ≤ Real.exp (A * (Complex.exp (P.f z)).re + B)
  boundary : ∀ z ∈ frontier Ω, ‖G z‖ ≤ Real.exp ((Z z).re + C) ∨
    (P.f z).re ≤ X ∧ ‖G z‖ ≤ Real.exp ((Z z).re + (C + loss))

namespace Band.Junction

variable {P : Band} {G W Z : ℂ → ℂ} (J : P.Junction G W Z)

lemma outer : closure J.Ω ⊆ P.O := J.inner.trans P.inner

lemma norm_divided {z : ℂ} {t : ℝ} (hz : z ∈ closure J.Ω) (ht : ‖G z‖ ≤ Real.exp ((Z z).re + t)) :
    ‖multiplyExp (-W) G z‖ ≤ Real.exp (t + J.ε) := by
  rw [norm_multiplyExp, Pi.neg_apply, neg_re]
  refine (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith [(abs_le.mp (J.error z hz)).1]

def normalized : Inner (multiplyExp (-W) G) where
  Ω := J.Ω
  b := J.b
  w := P.w
  hw := P.width
  ho := J.ho
  strip := fun z hz => ⟨J.left z hz, P.strip z (J.outer (subset_closure hz))⟩
  hF := by
    have ha : AnalyticOnNhd ℝ (fun z => Complex.exp (-W z)) J.Ω := fun z hz =>
      (J.divisor.differentiableOn.neg.cexp.analyticAt (J.ho.mem_nhds hz)).restrictScalars
    exact (ha.contDiffOn J.ho.uniqueDiffOn).mul J.smooth
  cont := J.divisor.continuousOn.neg.cexp.mul J.continuous
  M := Real.exp J.ε * (J.E.q * J.E.M)
  hM := by unfold Defects.M; positivity
  envelope := by
    intro z hz
    have hd := J.divisor.differentiableOn.neg.cexp.differentiableAt (J.ho.mem_nhds hz)
    have hg := (J.smooth.differentiableOn one_ne_zero).differentiableAt (J.ho.mem_nhds hz)
    have h := J.E.weighted hz (x := 0) fun i hi => (J.E.positive i hz hi).le
    rw [Real.exp_zero, one_mul] at h
    unfold multiplyExp
    rw [dbar_mul (hd.restrictScalars ℝ) hg, dbar_eq_zero hd, mul_zero, add_zero,
      norm_mul, norm_exp, Pi.neg_apply, neg_re, mul_assoc]
    exact mul_le_mul (Real.exp_le_exp.mpr (by linarith [J.lower z hz])) h
      (norm_nonneg _) (Real.exp_pos _).le
  ψ := P.ψ
  hψ := ⟨P.log_smooth.2.mono (subset_closure.trans J.inner), P.log_smooth.2.continuousOn.mono J.inner⟩
  escape := P.scale_escapes (subset_closure.trans J.outer) J.escape
  a := J.a
  ha := J.ha
  angle := fun z hz => P.inner_angle (J.outer hz) (J.angle z hz)
  A := J.A
  B := J.B + J.ε + J.A * P.δ
  hA := J.hA
  hB := add_nonneg (add_nonneg J.hB J.hε) (mul_nonneg J.hA P.δ_nonneg)
  growth := by
    intro z hz
    rw [norm_multiplyExp, Pi.neg_apply, neg_re, P.exp_ψ (J.outer (subset_closure hz))]
    refine (mul_le_mul_of_nonneg_left (J.growth z hz) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    have he := mul_le_mul_of_nonneg_left (abs_le.mp (P.scale.re_error z)).1 J.hA
    simp only [Function.comp_apply] at he
    linarith [J.lower z hz]
  C := J.C + J.ε
  L := J.loss
  X := J.X + 1
  hC := add_nonneg J.hC J.hε
  hL := J.hloss
  boundary := by
    intro z hz
    have hcl := frontier_subset_closure hz
    rcases J.boundary z hz with h | ⟨h₁,h₂⟩
    · exact Or.inl (J.norm_divided hcl h)
    right
    have he := (abs_re_le_norm _).trans (P.log_error (J.outer hcl))
    rw [sub_re] at he
    exact ⟨by linarith [(abs_le.mp he).2], by rw [add_right_comm]; exact J.norm_divided hcl h₂⟩

/-- Growth propagated to the later scale. The old growth constants A and B
are absent from the new estimate. -/
theorem propagate {z : ℂ} (hz : z ∈ J.Ω) :
    ‖G z‖ ≤ Real.exp ((Z z).re + J.C + 2 * J.ε + 2 * J.normalized.loss + J.normalized.left z) := by
  have h := J.normalized.growth_bound hz
  rw [norm_multiplyExp_le_iff, Pi.neg_apply, neg_re, neg_neg, ← Real.exp_add] at h
  refine h.trans (Real.exp_le_exp.mpr ?_)
  change J.C + J.ε + 2 * J.normalized.loss + J.normalized.left z + (W z).re ≤ _
  linarith [(abs_le.mp (J.error z (subset_closure hz))).2]

end Band.Junction
end Hilbert16.CauchyGreen

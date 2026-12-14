module

public import Hilbert16.Passage.InnerBand

@[expose] public section

/-! Construction of the inner maximum setting from estimates at a
junction. On a fixed path the loss on the chosen left segment is
finite, and its contribution vanishes on a tail. -/

noncomputable section

namespace Hilbert16.CauchyGreen.Band

open Set Filter Topology Maximum Gluing

variable {P : Band} {G W Z : ℂ → ℂ} {d b ε : ℝ} {v : ℝ → ℝ}

/-- Ordinary estimates at one transition. The divisor W is
holomorphic and has bounded error relative to Z. -/
structure JunctionBounds (P : Band) (G W Z : ℂ → ℂ) (d : ℝ) (v : ℝ → ℝ) : Prop where
  smooth : ∀ᶠ z in far (closedTube d v), ContDiffAt ℝ 1 G z
  divisor : ∀ᶠ z in far (closedTube d v), DifferentiableAt ℂ W z ∧ 0 ≤ (Z z).re
  error : ∃ k ≥ 0, ∀ᶠ z in far (closedTube d v), |(W z).re - (Z z).re| ≤ k
  defects : ∃ (S : Terms ℂ) (c k : ℝ), 0 < c ∧ 0 < k ∧ Exponential (closedTube d v) S c k ∧
    Control (far (closedTube d v)) S (dbar G)
  growth : ∃ A ≥ 0, ∃ B ≥ 0, ∀ᶠ z in far (closedTube d v),
    ‖G z‖ ≤ Real.exp (A * (Complex.exp (P.f z)).re + B)
  edge : ∃ C ≥ 0, ∀ᶠ z in far (closedTube d v), |z.im| = v z.re → ‖G z‖ ≤ Real.exp ((Z z).re + C)

lemma left_bounded (h : closedTube b v ⊆ P.D) :
    ∃ X, ∀ z ∈ closedTube b v, z.re = b → (P.f z).re ≤ X := by
  let F := fun t : ℝ => (P.f (Flags.point b t)).re
  have hm (t : ℝ) (ht : t ∈ Icc (-v b) (v b)) : Flags.point b t ∈ P.O := by
    refine P.inner (h ?_)
    simpa only [closedTube,mem_ofPred_eq,Flags.point_re,Flags.point_im,le_refl,true_and] using abs_le.mpr ht
  have hc : ContinuousOn F (Icc (-v b) (v b)) := fun t ht =>
    (Complex.continuous_re.continuousAt.comp
      ((P.hf.continuousOn.continuousAt (P.outerOpen.mem_nhds (hm t ht))).comp
        (Flags.point_deriv b t).continuousAt)).continuousWithinAt
  obtain ⟨X,hX⟩ := (isCompact_Icc.image_of_continuousOn hc).bddAbove
  refine ⟨X,fun z hz he => hX ⟨z.im,abs_le.mp (he ▸ hz.2),?_⟩⟩
  unfold F
  rw [← he,Flags.point_re_im]

namespace InnerBand

variable (D : P.InnerBand d v ε) (H : JunctionBounds P G W Z d v)
include D H

/-- Build the junction data, hence the normalized maximum setting,
with the full open tube as its domain. -/
theorem junction : ∃ b ≥ d, ∃ J : P.Junction G W Z, J.Ω = tube b v := by
  obtain ⟨S,c,k,hc,hk,hs,hg⟩ := H.defects
  obtain ⟨_,_,t,ht⟩ := hg.defects hs hc hk
  obtain ⟨δ,hδ,he⟩ := H.error
  obtain ⟨A,hA,B,hB,hgrowth⟩ := H.growth
  obtain ⟨C,hC,hedge⟩ := H.edge
  obtain ⟨u,hu⟩ := eventually_far.mp (D.inside.and (D.angle.and (H.smooth.and
    (H.divisor.and (he.and (hgrowth.and hedge))))))
  let b := max d (max t u)
  have hb : d ≤ b := le_max_left _ _
  have hb' : t ≤ b := (le_max_left _ _).trans (le_max_right _ _)
  have hb'' : u ≤ b := (le_max_right _ _).trans (le_max_right _ _)
  have hp (x) (hx : b ≤ x) := D.pos _ (hb.trans hx)
  have hcl := closure_tube D.cont hp
  have hm : closedTube b v ⊆ closedTube d v := fun _ hz => ⟨hb.trans hz.1,hz.2⟩
  have ho : tube b v ⊆ closedTube b v := fun _ hz => ⟨hz.1.le,hz.2.le⟩
  have h₀ (z) (hz : z ∈ closedTube b v) := hu z (hm hz) (hb''.trans hz.1)
  have h₁ (z) (hz : z ∈ closure (tube b v)) := h₀ _ (hcl ▸ hz)
  obtain ⟨E,_,_,_⟩ := ht (tube b v) (ho.trans hm) (fun _ hz => hb'.trans hz.1.le)
  obtain ⟨X,hX⟩ := left_bounded (fun _ hz => (h₀ _ hz).1)
  let J : P.Junction G W Z := {
    Ω := tube b v
    ho := tube_isOpen D.cont
    b := b
    left := fun _ hz => hz.1
    inner := fun _ hz => (h₁ _ hz).1
    smooth := fun _ hz => (h₀ _ (ho hz)).2.2.1.contDiffWithinAt
    continuous := fun _ hz => (h₁ _ hz).2.2.1.continuousAt.continuousWithinAt
    divisor := ⟨fun _ hz => (h₀ _ (ho hz)).2.2.2.1.1.differentiableWithinAt,
      fun _ hz => (h₁ _ hz).2.2.2.1.1.continuousAt.continuousWithinAt⟩
    ε := δ
    hε := hδ
    error := fun _ hz => (h₁ _ hz).2.2.2.2.1
    lower := by
      intro z hz
      obtain ⟨_,_,_,⟨_,hpos⟩,he,_⟩ := h₀ _ (ho hz)
      linarith [(abs_le.mp he).1]
    E := E
    escape := by
      intro t
      obtain ⟨R,hR⟩ := D.escape t
      exact ⟨R,fun z hz => hR z (hm (ho hz))⟩
    a := ε/8
    ha := div_pos D.epsilon (by norm_num)
    angle := fun _ hz => (h₁ _ hz).2.1
    A := A
    B := B
    C := C
    X := X
    loss := A*Real.exp X+B
    hA := hA
    hB := hB
    hC := hC
    hloss := by positivity
    growth := fun _ hz => (h₀ _ (ho hz)).2.2.2.2.2.1
    boundary := by
      intro z hz
      rw [frontier_tube D.cont hp] at hz
      obtain ⟨hz,hz'⟩ := hz
      obtain ⟨_,_,_,⟨_,hpos⟩,_,hg,hedge⟩ := h₀ _ hz
      rcases hz' with hleft | he
      · have h := hX z hz hleft
        have hZ : (Complex.exp (P.f z)).re ≤ Real.exp X := by
          rw [Complex.exp_re]
          exact (mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _)).trans
            (Real.exp_le_exp.mpr h)
        exact .inr ⟨h,hg.trans (Real.exp_le_exp.mpr (by
          linarith only [mul_le_mul_of_nonneg_left hZ hA,hpos,hC]))⟩
      exact .inl (hedge he) }
  exact ⟨b,hb,J,rfl⟩

/-- Propagation on the whole closed inner band. On a terminal step
take W and Z both zero. -/
theorem propagate : ∃ C : ℝ, ∀ᶠ z in far (closedTube d v), ‖G z‖ ≤ Real.exp ((Z z).re + C) := by
  obtain ⟨b,hb,J,hJ⟩ := D.junction H
  obtain ⟨C,hC,hbound⟩ := H.edge
  let K := J.C + 2*J.ε + 2*J.normalized.loss + 1
  let T := J.normalized.X + 2*Real.log (1+J.normalized.L/Real.cos (Real.pi/4))
  obtain ⟨R,hR⟩ := J.normalized.escape (Real.exp T)
  refine ⟨max K C,?_⟩
  obtain ⟨R',hR'⟩ := eventually_far.mp hbound
  refine eventually_far.mpr ⟨max (b+1) (max R R'),fun z hz hr => ?_⟩
  obtain ⟨hu,hr,hr'⟩ := (max_le_iff.mp hr).imp_right max_le_iff.mp
  rcases hz.2.eq_or_lt with he | he
  · exact (hR' z hz hr' he).trans (Real.exp_le_exp.mpr (add_le_add_right (le_max_right _ _) _))
  have hm : z ∈ J.Ω := by rw [hJ]; exact ⟨by linarith,he⟩
  have hp := hR z hm hr
  rw [Complex.exp_re] at hp
  have hh := Real.exp_le_exp.mp
    (hp.trans (mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _)))
  have ht := J.normalized.left_le_one hh
  exact (J.propagate hm).trans (Real.exp_le_exp.mpr (by
    have := le_max_left K C
    unfold K at this ⊢
    linarith only [this,ht]))

end InnerBand
end Hilbert16.CauchyGreen.Band


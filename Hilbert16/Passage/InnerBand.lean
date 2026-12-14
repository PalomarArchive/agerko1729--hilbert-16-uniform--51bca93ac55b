module

public import Hilbert16.Passage.Heights

@[expose] public section

/-! The angular margin for both barriers in Lemma 6.10. A large
real part of the uncorrected scale absorbs the phase error from
the additive correction. -/

noncomputable section

open Set Filter Topology

namespace Hilbert16.CauchyGreen.Band

variable (P : Band) {v : ℝ → ℝ} {d ε : ℝ}

/-- Inner junction data, in uncorrected coordinates. -/
structure InnerBand (P : Band) (d : ℝ) (v : ℝ → ℝ) (ε : ℝ) : Prop where
  cont : Continuous v
  pos : ∀ u, d ≤ u → 0 < v u
  epsilon : 0 < ε
  inside : ∀ᶠ z in Gluing.far (closedTube d v), z ∈ P.D
  escape : Maximum.Escapes (closedTube d v) (Complex.exp ∘ P.f)
  sector : ∀ z ∈ closedTube d v, |(P.f z).im| ≤ Real.pi / 2
  margin : ∀ z ∈ closedTube d v, ε * |z.im| ≤ 2 * Real.cos (P.f z).im

variable {P} (D : P.InnerBand d v ε)
include D

lemma InnerBand.angle : ∀ᶠ z in Gluing.far (closedTube d v),
    2 * |(ε/8) * z.im| + |(P.f z).im| + 3/2 * P.δ * Real.exp (-(P.f z).re) ≤ Real.pi/2 := by
  obtain ⟨R,hR⟩ := D.escape 1
  refine Gluing.eventually_far.mpr ⟨R,fun z hz hr => ?_⟩
  have hp := hR z hz hr
  rw [Function.comp_apply,Complex.exp_re] at hp
  have he : Real.exp (-(P.f z).re) ≤ Real.cos (P.f z).im := by
    rw [Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _),mul_comm]
    exact hp
  have ha := (Flags.cos_right_angle (abs_nonneg _) (D.sector z hz)).2
  rw [Real.cos_abs] at ha
  rw [abs_mul,abs_of_pos (div_pos D.epsilon (by norm_num))]
  linarith [D.margin z hz,Real.exp_pos (-(P.f z).re),
    mul_le_mul_of_nonneg_right P.δ_small (Real.exp_pos (-(P.f z).re)).le]

end Hilbert16.CauchyGreen.Band

namespace Hilbert16.Flags.Layout

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {i j : Fin (n+1)}
  {A B C K U ε δ M T : ℝ} {N : ℕ} {v : ℝ → ℝ} {P : CauchyGreen.Band}

namespace GoodLevels

variable (D : L.GoodLevels a b i B ε v)
include D

lemma margin_width {z : ℂ} (hz : z ∈ CauchyGreen.closedTube (-B) v) :
    ε * |z.im| ≤ 2 * L.cosine a b i z := by
  have hc : 0 ≤ L.cosine a b i z := Real.cos_nonneg_of_mem_Icc (abs_le.mp (D.sector _ hz))
  linarith only [mul_le_mul_of_nonneg_left (D.margin _ hz) (abs_nonneg z.im),
    mul_le_mul_of_nonneg_right (D.short _ hz).le hc]

lemma inner_band (hf : P.f = L.path a b i)
    (hs : ∀ᶠ z in Gluing.far (CauchyGreen.closedTube (-B) v), z ∈ P.D)
    (hv : Tendsto (L.junctionWeight a b i) atTop atTop)
    (ha : ∀ z ∈ CauchyGreen.closedTube (-B) v,
      Real.exp (L.realPath a b i z.re) / 2 * L.cosine a b i z ≤ L.reScale a b i z) :
    P.InnerBand (-B) v ε := by
  refine ⟨D.continuous,D.pos,D.epsilon,hs,?_,by rw [hf]; exact D.sector,?_⟩
  · intro t
    obtain ⟨R,hR⟩ := eventually_atTop.mp ((hv.const_mul_atTop (half_pos D.epsilon)).eventually_ge_atTop t)
    refine ⟨R,fun z hz hr => ?_⟩
    rw [hf,Function.comp_apply]
    apply le_trans ((hR _ hr).trans ?_) (ha z hz)
    change ε/2 * L.junctionWeight a b i z.re ≤ _
    rw [junctionWeight,← mul_div_assoc,div_le_iff₀ (D.rate _ hz.1)]
    linarith only [mul_le_mul_of_nonneg_left (D.margin _ hz) (Real.exp_pos (L.realPath a b i z.re)).le]
  rw [hf]
  exact fun z hz => D.margin_width hz

lemma along (hf : P.f = L.path a b i)
    (hs : ∀ᶠ z in Gluing.far (CauchyGreen.closedTube (-B) v), z ∈ P.D)
    {B' : ℝ} (D' : L.Along a b M A B' C U δ N j T) (hB : B ≤ B') (hC : 2 ≤ C) :
    P.InnerBand (-B) v ε :=
  D.inner_band hf hs (D'.junction_grows i) fun z hz => (D'.strip i z
    ⟨(neg_le_neg hB).trans hz.1,(D.short _ hz).le.trans hC,D.sector _ hz⟩).amplitude.1

lemma inside (h : P.D = envelope (-B) (L.rate a b i)) :
    CauchyGreen.closedTube (-B) v ⊆ P.D := by
  intro z hz
  rw [h]
  exact ⟨by linarith [hz.1],(lt_div_iff₀ (D.rate _ hz.1)).mpr (D.short _ hz)⟩

end GoodLevels
end Hilbert16.Flags.Layout


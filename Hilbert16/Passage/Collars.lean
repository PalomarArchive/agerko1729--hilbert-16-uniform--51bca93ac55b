module

public import Hilbert16.Passage.Preparation

@[expose] public section

/-! Good collars and the receding points of §6.2. -/

noncomputable section

namespace Hilbert16.Flags.Layout

open Filter Set Topology

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) (a : α) (b : Fin (n+1) → ℂ → ℂ) {i j : Fin (n+1)} {G : Expansion.Level}
  {M K A B C U ε J T p d : ℝ} {N : ℕ} {z : ℂ}

/-- A collar contains the contours with parameter ranging between
two thirds and three halves of the specified parameter. -/
def goodCollar (i : Fin (n+1)) (ε : ℝ) : Set ℂ :=
  {z | |z.im| * L.rate a b i z.re ≤ 2 ∧ |(L.path a b i z).im| ≤ Real.pi/2 ∧
    2/3*ε ≤ L.rate a b i z.re * L.cosine a b i z ∧ L.rate a b i z.re * L.cosine a b i z ≤ 3/2*ε}

def CollarData (i : Fin (n+1)) : Prop := ∀ ε > 0, ∀ᶠ z in Gluing.far (L.goodCollar a b i ε),
  0 ≤ L.junctionWeight a b i z.re ∧ ε/3 * L.junctionWeight a b i z.re ≤ L.reScale a b i z ∧
    L.reScale a b i z ≤ 3*ε * L.junctionWeight a b i z.re

variable {L a b}

def CollarData.collars (D : L.CollarData a b i) : Expansion.Collars ℂ where
  V z := L.junctionWeight a b i z.re
  Z z := Complex.exp (L.path a b i z)
  points ε := Gluing.far (L.goodCollar a b i ε)
  bounds := eventually_mem_nhdsWithin.mono fun _ h => D _ h

lemma collar_estimate (hr : 0 < L.rate a b j z.re) (hz : z ∈ L.goodCollar a b j ε)
    (h₁ : Real.exp (L.realPath a b j z.re)/2 * L.cosine a b j z ≤ L.reScale a b j z)
    (h₂ : L.reScale a b j z ≤ 2 * Real.exp (L.realPath a b j z.re) * L.cosine a b j z) :
    0 ≤ L.junctionWeight a b j z.re ∧ ε/3 * L.junctionWeight a b j z.re ≤ L.reScale a b j z ∧
      L.reScale a b j z ≤ 3*ε * L.junctionWeight a b j z.re := by
  have he := (Real.exp_pos (L.realPath a b j z.re)).le
  unfold junctionWeight
  refine ⟨div_nonneg he hr.le,?_,?_⟩
  · rw [← mul_div_assoc,div_le_iff₀ hr]
    linarith only [mul_le_mul_of_nonneg_right h₁ hr.le,mul_le_mul_of_nonneg_left hz.2.2.1 he]
  rw [← mul_div_assoc,le_div_iff₀ hr]
  linarith only [mul_le_mul_of_nonneg_right h₂ hr.le,mul_le_mul_of_nonneg_left hz.2.2.2 he]

lemma Along.collarData (D : L.Along a b M A B C U ε N i T) (hC : 2 ≤ C) (j : Fin (n+1)) :
    L.CollarData a b j := by
  intro ε _
  refine Gluing.eventually_far.mpr ⟨-B,fun z hz hu => ?_⟩
  have hh := (D.strip j z ⟨hu,hz.1.trans hC,hz.2.1⟩).amplitude
  exact collar_estimate ((D.track.log _).speed_pos hu) hz hh.1 hh.2

/-- A logarithm with unit accuracy on the faster strip and the phase
margin near the axis on the slower strip. -/
structure SlabData (L : Layout f l n) (a : α) (b : Fin (n+1) → ℂ → ℂ)
    (i : Fin (n+1)) (O : Set ℂ) (ψ : ℂ → ℂ) (d W : ℝ) : Prop where
  contains : ∀ z, d ≤ z.re → |z.im| * L.rate a b (prev i) z.re < 2 → z ∈ O
  angle : ∀ z, d ≤ z.re → 4*|z.im| * L.rate a b (prev i) z.re ≤ 1 →
    |(L.path a b (prev i) z).im| ≤ 1/2
  proxy : ∀ z, d ≤ z.re → |z.im| * L.rate a b i z.re ≤ W →
    DifferentiableAt ℂ ψ z ∧ |(ψ z).re - L.realPath a b i z.re| ≤ 1 ∧
      |(ψ z).im - z.im * L.rate a b i z.re| ≤ 1

namespace Passage

variable (H : L.Passage a b i G) {ψ : ℂ → ℂ}

lemma wide (hC : 2 ≤ H.C) (D : L.SlabData a b i H.P.O ψ d H.span) :
    H.Wide ψ (max d (-H.B)) := by
  have hh {z} (hz : z ∈ H.closedWindow (max d (-H.B))) :=
    D.proxy z ((le_max_left _ _).trans hz.1) hz.2.1
  refine ⟨?_,fun _ hz => (hh hz).1,fun _ hz => (hh hz).2.1,fun _ hz => (hh hz).2.2⟩
  intro z hz
  obtain ⟨hu,hb⟩ := max_le_iff.mp hz.1
  have hw := H.window_slope (le_max_right _ _) hz
  have ht := D.angle z hu hw
  have hs : |(L.path a b (prev i) z).im| ≤ Real.pi/2 := ht.trans (by linarith [Real.pi_gt_three])
  refine ⟨D.contains z hu (by linarith),⟨hb,by linarith,hs⟩,?_⟩
  have ha := (cos_right_angle (abs_nonneg _) hs).1
  rw [Real.cos_abs] at ha
  unfold cosine
  linarith [Real.pi_gt_three]

lemma short_outer {z : ℂ} (D : L.SlabData a b i H.P.O ψ d H.span) (hd : d ≤ z.re)
    (hb : -H.B ≤ z.re) (hz : H.height z ≤ 2) : z ∈ H.P.O := by
  apply D.contains z hd
  by_cases h : z.im = 0
  · simp [h]
  have hp := H.along.speed_fast hb
  unfold speedAt at hp
  exact (mul_lt_mul_of_pos_left (by linarith) (abs_pos.mpr h)).trans_le hz

/-- The collar conclusion with the actual scale and good contours.
It applies equally to a holomorphic logarithm and to an adjusted one. -/
theorem collar_targets (hC : 2 ≤ H.C) (D : L.SlabData a b i H.P.O ψ d H.span) (hK : 2*H.span ≤ H.K)
    (F : L.CollarData a b i) : G.Targets F.collars := by
  refine H.targets (H.wide hC D) hK (Eventually.of_forall fun ε => ⟨?_,?_⟩)
  · exact tendsto_comap.mono_left inf_le_left
  refine Gluing.eventually_far.mpr ⟨max d (-H.B),fun z hz hu => ?_⟩
  obtain ⟨hd,hb⟩ := max_le_iff.mp hu
  exact ⟨H.short_outer D hd hb hz.1,⟨hb,hz.1.trans hC,hz.2.1⟩,hz.1.trans (by norm_num),rfl⟩

end Passage
end Hilbert16.Flags.Layout


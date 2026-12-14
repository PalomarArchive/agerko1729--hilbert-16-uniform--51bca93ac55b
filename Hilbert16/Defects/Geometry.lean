module

public import Hilbert16.Defects.Realization

@[expose] public section

/-! Size of collar and central targets (§5.4) and geometry of the
large-slope tube (§5.14). -/

noncomputable section

namespace Hilbert16.Flags.Layout.Along

open Filter Function Set Topology Defects

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {i j : Fin (n+1)}
  {M K A B C U ε J T p c : ℝ} {N : ℕ} {z : ℂ}
  (D : L.Along a b M A B C U ε N i T)

include D

/-- The lower bound only needs membership in the first sector at i.
It holds throughout the collar and the transition to the side. -/
lemma collar_size (hp : p ∈ Icc 2 U) (hz : L.FirstSector a b B C i z) :
    (1/64:ℝ) * Real.exp (L.realPath a b (prev i) z.re) * L.speedAt a b i z.re /
      L.rate a b i z.re ≤ (L.sideFn a b (prev i) A p z).re := by
  have hi := prev_lt D.track.nz
  have ht := D.strip i z hz
  have hs := D.strip (prev i) z (D.nest hi.le hz)
  have hr : 0 < L.rate a b i z.re := (D.track.log _).speed_pos hz.1
  have hh := (ht.phases _ hi).lower
  have hc := Real.cos_nonneg_of_mem_Icc (abs_le.mp ht.sector)
  have h₁ : L.speedAt a b i z.re ≤ 16*L.rate a b i z.re*L.cosine a b (prev i) z :=
    (le_add_of_nonneg_left (mul_nonneg hr.le hc)).trans hh
  have h₂ := (D.smaller hi hz hp).2
  rw [div_le_iff₀ hr]
  have h₃ : Real.exp (L.realPath a b (prev i) z.re) * L.cosine a b (prev i) z ≤
      4 * (L.sideFn a b (prev i) A p z).re := by
    unfold cosine
    unfold reScale at h₂
    linarith only [hs.amplitude.1,h₂]
  linarith only [mul_le_mul_of_nonneg_left h₁ (Real.exp_pos (L.realPath a b (prev i) z.re)).le,
    mul_le_mul_of_nonneg_left h₃ hr.le]

lemma collar_upper (hz : L.FirstSector a b B C i z) (hJ : 0 ≤ J)
    (hc : L.rate a b i z.re * L.cosine a b i z ≤ J) :
    L.reScale a b (prev i) z ≤ 16*(1+J)*Real.exp (L.realPath a b (prev i) z.re)*
      L.speedAt a b i z.re / L.rate a b i z.re := by
  have hi := prev_lt D.track.nz
  have ht := D.strip i z hz
  have hs := D.strip (prev i) z (D.nest hi.le hz)
  have hr : 0 < L.rate a b i z.re := (D.track.log _).speed_pos hz.1
  have hh := (ht.phases _ hi).upper
  have hg : 1 ≤ L.speedAt a b i z.re := by
    have hg := D.track.g.fast hz.1
    rwa [D.track.speed hz.1] at hg
  have h₁ : L.rate a b i z.re * L.cosine a b (prev i) z ≤ 8*(1+J)*L.speedAt a b i z.re := by
    change L.rate a b i z.re * L.cosine a b (prev i) z ≤
      8*(L.rate a b i z.re * L.cosine a b i z + L.speedAt a b i z.re) at hh
    linarith only [hh,hc,mul_le_mul_of_nonneg_left hg hJ]
  have h₂ : L.reScale a b (prev i) z ≤ 2 * Real.exp (L.realPath a b (prev i) z.re) *
      L.cosine a b (prev i) z := hs.amplitude.2
  rw [le_div_iff₀ hr]
  linarith only [mul_le_mul_of_nonneg_left h₁ (Real.exp_pos (L.realPath a b (prev i) z.re)).le,
    mul_le_mul_of_nonneg_right h₂ hr.le]

lemma central_size (hz : L.FirstSector a b B C (prev i) z) (hp : p ∈ Icc 2 U)
    (hc : 0 < c) (hT : ε ≤ 2*c*T) (hη : 4*c ≤ L.cosine a b (prev i) z) :
    c * Real.exp (L.realPath a b (prev i) z.re) ≤ (L.sideFn a b (prev i) A p z).re ∧
      L.reScale a b (prev i) z / 2 ≤ (L.sideFn a b (prev i) A p z).re := by
  have hs := D.strip (prev i) z hz
  have hr : 0 < L.rate a b (prev i) z.re := (D.track.log _).speed_pos hz.1
  have ht : T ≤ 2 * L.rate a b (prev i) z.re :=
    (D.large _ hz.1).1.trans (by linarith [(D.track.value (prev i) _ hz.1).lower])
  have h₁ : ε ≤ L.rate a b (prev i) z.re * L.cosine a b (prev i) z := by
    linarith only [hT,mul_le_mul_of_nonneg_left hη hr.le,mul_le_mul_of_nonneg_left ht hc.le]
  have hh := hs.lower p hp h₁
  refine ⟨?_,hh⟩
  have h₂ : Real.exp (L.realPath a b (prev i) z.re) / 2 * L.cosine a b (prev i) z ≤
      L.reScale a b (prev i) z := hs.amplitude.1
  exact (show c * Real.exp (L.realPath a b (prev i) z.re) ≤ L.reScale a b (prev i) z / 2 by
    linarith [mul_le_mul_of_nonneg_left hη (Real.exp_pos (L.realPath a b (prev i) z.re)).le]).trans hh

/-- The adjacent phase may already be outside its first sector in the tube. -/
lemma tube_size (hz : L.FirstSector a b B C (prev i) z) (hK : 8 ≤ K)
    (hw : 2 * |z.im| * L.rate a b i z.re ≤ K)
    (hs : 4 * |z.im| * L.rate a b (prev i) z.re ≤ 1) :
    1 ≤ K * L.cosine a b (prev i) z ∧ |z.im| * L.realPath a b i z.re ≤ K := by
  have hh := D.strip (prev i) z hz
  have h₁ := (cos_right_angle (abs_nonneg _) hz.2.2).1
  rw [Real.cos_abs] at h₁
  have hp : 1/4 ≤ L.cosine a b (prev i) z := by
    unfold cosine
    linarith only [h₁,hh.phase,hs,Real.two_le_pi]
  have h₂ := mul_le_mul_of_nonneg_left (D.track.value i _ hz.1).lower (abs_nonneg z.im)
  exact ⟨by nlinarith, by linarith⟩

end Hilbert16.Flags.Layout.Along


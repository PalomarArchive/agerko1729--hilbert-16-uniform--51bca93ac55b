module

public import Hilbert16.Passage.Direct

@[expose] public section

/-! Direct alternatives at all receding targets. -/

noncomputable section

namespace Hilbert16.Flags.Layout.Passage

open Filter Set Topology Defects

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {i : Fin (n+1)} {G : Expansion.Level}
  {H : L.Passage a b i G} {z : ℂ} {R : ℝ}

def Central (H : L.Passage a b i G) (z : ℂ) : Prop :=
  L.FirstSector a b H.B H.C (prev i) z ∧ 1/16 ≤ L.cosine a b (prev i) z

namespace Active

variable (h : H.Active R z.re)

include h

lemma center_size (hc : H.Central z) :
    (1/64:ℝ)*Real.exp (L.realPath a b (prev i) z.re) ≤ (H.P.L z).re ∧
      L.reScale a b (prev i) z / 2 ≤ (H.P.L z).re := by
  have hs := H.along.strip (prev i) z hc.1
  have hp : 0 < L.rate a b (prev i) z.re := (H.along.track.log _).speed_pos h.forward
  have ht : H.ε ≤ L.rate a b (prev i) z.re * L.cosine a b (prev i) z := by
    linarith [h.margin,(H.along.track.value (prev i) _ h.forward).lower,
      mul_le_mul_of_nonneg_left hc.2 hp.le]
  rw [H.side_eq]
  have hh := hs.lower H.p H.hp ht
  refine ⟨?_,hh⟩
  have ha : Real.exp (L.realPath a b (prev i) z.re) / 2 * L.cosine a b (prev i) z ≤
    L.reScale a b (prev i) z := hs.amplitude.1
  exact (show _ ≤ L.reScale a b (prev i) z / 2 by
    linarith [mul_le_mul_of_nonneg_left hc.2 (Real.exp_pos (L.realPath a b (prev i) z.re)).le]).trans hh

lemma size_bound (hc : H.Central z ∨ L.FirstSector a b H.B H.C i z) :
    L.collarSize a b i z.re ≤ (H.P.L z).re ∧ L.reScale a b (prev i) z / 2 ≤ (H.P.L z).re := by
  rcases hc with hc | hc
  · have ht := h.center_size hc
    exact ⟨(H.along.side_size h.forward).2.trans ht.1,ht.2⟩
  rw [H.side_eq]
  exact ⟨H.along.collar_size H.hp hc,(H.along.smaller (prev_lt H.along.track.nz) hc H.hp).2⟩

lemma mem_band (hz : z ∈ H.P.O) (hc : H.Central z ∨ L.FirstSector a b H.B H.C i z) :
    z ∈ H.P.W := by
  apply H.P.subset_W
  exact ⟨hz,h.height,by linarith [h.size,(h.size_bound hc).1,H.P.δ_small,
    (abs_le.mp (H.P.side.re_error z)).1]⟩

/-- Bounded slope (§6.15). -/
theorem bounded (hz : z ∈ H.P.O) (hc : H.Central z ∨ L.FirstSector a b H.B H.C i z)
    (hr : L.speedAt a b i z.re ≤ R * L.rate a b (prev i) z.re) :
    Nonempty (G.Direct z (H.multiple R / 1024 * L.junctionWeight a b i z.re) H.bounds.budget) := by
  obtain ⟨hs,hZ⟩ := h.size_bound hc
  refine h.direct hz hs hZ h.slope ?_ ?_
  · have hm := H.along.collar_weight h.forward
    have hp : 0 ≤ H.multiple R * L.targetWeight a b i z.re := by linarith [h.slope,H.bounds.C_nonneg]
    linarith only [mul_le_mul_of_nonneg_left hs hp,congrArg (H.multiple R * ·) hm]
  intro w X W B' hv he hrel
  have ht := he.collar z.re hv hr _ hs hrel
  have hp := collarFactor_pos H.K R (1/64) (1/8)
  unfold multiple
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_left ht H.pos.le]

/-- Central decay rate, fixed before the finite request (§6.16, Step 1). -/
theorem central (hz : z ∈ H.P.O) (hc : H.Central z) :
    Nonempty (G.Direct z (Real.exp (fixedExponent H.M * L.realPath a b i z.re)) H.bounds.budget) := by
  obtain ⟨hs,hZ⟩ := h.size_bound (.inl hc)
  have ha := (h.center_size hc).1
  refine h.direct hz hs hZ h.center ?_ ?_
  · have hp : 0 ≤ L.gapAt a b i z.re := (H.along.track.g.pos h.forward).le
    have hq : 0 ≤ L.realPath a b (prev i) z.re := ((H.along.track.log _).pos h.forward).le
    let E := exponent H.M (1/64) (1/8)
    let x := fixedExponent H.M * L.realPath a b i z.re
    have h₁ : Real.exp x * Real.exp x ≤
        Real.exp (E * L.gapAt a b i z.re) * Real.exp (L.realPath a b (prev i) z.re) := by
      rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
      have hj := mul_le_mul_of_nonneg_right (fixed_le H.M) hp
      have hk := mul_le_mul_of_nonneg_right (fixed_one H.M) hq
      unfold gapAt at hj ⊢
      unfold x E
      linarith
    have hv : 1024 ≤ Real.exp x := h.gain
    change 16 * Real.exp x ≤ Real.exp (E * L.gapAt a b i z.re) * (H.P.L z).re
    linarith only [h₁,mul_le_mul_of_nonneg_right hv (Real.exp_pos x).le,
      mul_le_mul_of_nonneg_left ha (Real.exp_pos (E * L.gapAt a b i z.re)).le]
  intro w X W B' hv he hrel
  rw [mul_comm]
  exact he.central z.re hv _ ha hrel

end Active
end Hilbert16.Flags.Layout.Passage


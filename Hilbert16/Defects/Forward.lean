module

public import Hilbert16.Defects.Geometry

@[expose] public section

/-! Defect comparisons on the forward ray. -/

noncomputable section

namespace Hilbert16.Flags.Layout

open Filter Function Set Topology Defects

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) (a : α) (b : Fin (n+1) → ℂ → ℂ) {i j : Fin (n+1)}
  {M K A B C U ε J T X W c ρ R q Y : ℝ} {N : ℕ} {z : ℂ}

def targetWeight (i : Fin (n+1)) (u : ℝ) := Real.exp (L.gapAt a b i u) / L.speedAt a b i u

/-- All four comparisons with a specified defect, and the whole-band
loss and real-part divergence. The constants and threshold are uniform
in the point, support, target, test function and anchor. -/
structure CostBounds (M K B c ρ R q Y : ℝ) (i : Fin (n+1)) (z : ℂ) (X W : ℝ) : Prop where
  envelope : Real.exp (Real.exp z.re / 2) ≤ W
  growth : Y * (1 + L.reScale a b (prev i) z + L.realPath a b (prev i) z.re) ≤ q * W
  difference : Y ≤ X - (L.path a b (prev i) z).re
  tube : 2 * |z.im| * L.rate a b i z.re ≤ K → 4 * |z.im| * L.rate a b (prev i) z.re ≤ 1 →
    L.junctionWeight a b i z.re ≤ (factor K + 1) * W
  collar : ∀ v, -B ≤ v → L.speedAt a b i v ≤ R * L.rate a b (prev i) v →
    ∀ y, c * Real.exp (L.realPath a b (prev i) v) * L.speedAt a b i v / L.rate a b i v ≤ y →
      ρ * y ≤ L.reScale a b (prev i) z →
      L.reScale a b (prev i) z * L.targetWeight a b i v ≤ collarFactor K R c ρ * W
  central : ∀ v, -B ≤ v → ∀ y, c * Real.exp (L.realPath a b (prev i) v) ≤ y →
    ρ * y ≤ L.reScale a b (prev i) z →
    L.reScale a b (prev i) z * Real.exp (exponent M c ρ * L.gapAt a b i v) ≤ q * W

/-- A condition involving the formula of the defect and its support. -/
def Comparisons (M K A B C U ε J c ρ R q Y : ℝ) (i : Fin (n+1)) : Prop :=
  ∀ j, prev i ≤ j → ∀ z, L.FirstSector a b B C j z → ∀ X W,
    L.DefectForm a b A U ε J i j z X W → L.CostBounds a b M K B c ρ R q Y i z X W

variable {L a b} (P : Request M C U ε J K N)

include P in
theorem Request.comparisons (hM : 0 < M) (hc : 0 < c) (hρ : 0 < ρ)
    (hR : 0 ≤ R) (hq : 0 < q) (hY : 0 ≤ Y) :
    ∃ T, ε ≤ 2*c*T ∧ ∀ {a b i B}, L.Along a b M A B C U ε N i T →
      L.Comparisons a b M K A B C U ε J c ρ R q Y i := by
  obtain ⟨T,hT⟩ := Weight.estimates hM hc hρ (show 2 ≤ K by linarith [P.large]) P.order
    hR hq (show 0 ≤ Y+1 by linarith)
  let t := max T (ε / (2*c))
  have ht : T ≤ t := le_max_left _ _
  have he : ε ≤ 2*c*t := by rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp (le_max_right _ _)
  refine ⟨t,he,?_⟩
  intro a b i B D j hj z hz X W form
  let Q := D.site P hj hz form
  obtain ⟨H,h,HX,HW⟩ := D.valid P hj hz form
  have hs := D.nest hj hz
  have hv := D.large _ hz.1
  have h₀ := hT Q.point H (ht.trans hv.1) h
  have hg : T ≤ Q.point.g.val Q.point.u := ht.trans hv.2
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact ((Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (D.floor _ hz.1) two_pos.le)).trans
      h₀.envelope).trans_eq HW
  · have h₁ := h₀.growth hg
    rw [HW] at h₁
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (by linarith [Q.point.nonneg,Q.point.one_le_τ] : 0 ≤ 1 + Q.point.x + Q.point.τ.val Q.point.u)).trans h₁
  · have h₁ := h₀.difference hg
    rw [HX] at h₁
    change Y+1 ≤ X - L.realPath a b (prev i) z.re at h₁
    linarith [(abs_le.mp (D.strip _ z hs).real_error).2]
  · intro hw hh
    obtain ⟨hp,hf⟩ := D.tube_size hs P.large hw hh
    have h₁ := h₀.tube hp (by rw [Q.top]; exact hf)
    rw [Q.tube,HW] at h₁
    exact h₁
  · intro v hv' hh y hy hr
    have hd : Q.point.g.speed v = L.speedAt a b i v := D.track.speed hv'
    have hu : Q.point.g.speed v + Q.point.τ.speed v = L.rate a b i v := by
      rw [hd]
      exact sub_add_cancel _ _
    have h₁ := h₀.collar v hv' (ht.trans (D.large _ hv').1) (by rw [hd]; exact hh)
      y (by rw [hu,hd]; exact hy) hr
    rw [HW,Rate.weight,hd] at h₁
    exact h₁
  · intro v hv' y hy hr
    have h₁ := h₀.central D.track.adj Q.upper v hv' (ht.trans (D.large _ hv').2) y hy hr
    rw [HW] at h₁
    exact h₁

/-- Comparison of the uncorrected weights (B1)–(B4), with a central
exponent fixed before the finite request. -/
theorem Fixed.forward_comparisons [l.NeBot] (H : L.Fixed M) (hi : i ≠ 0) (hA : M ≤ A)
    (P : Request M C U ε J K N) (he : 0 < ε) (hc : 0 < c) (hρ : 0 < ρ)
    (hR : 0 ≤ R) (hq : 0 < q) (hY : 0 ≤ Y) (D : ℝ) :
    ∃ T, ε ≤ 2*c*T ∧ ∀ᶠ a in l, ∀ b, L.Holo B D b →
      L.Along a b M A B C U ε N i T ∧ L.Comparisons a b M K A B C U ε J c ρ R q Y i := by
  obtain ⟨T,h₁,h₂⟩ := P.comparisons (L := L) (A := A) H.pos hc hρ hR hq hY
  refine ⟨T,h₁,?_⟩
  filter_upwards [H.along (B := B) (C := C) (T := T) (Y := D) hi hA P.polynomial he] with a ha b hb
  exact ⟨ha b hb,h₂ (ha b hb)⟩

end Hilbert16.Flags.Layout


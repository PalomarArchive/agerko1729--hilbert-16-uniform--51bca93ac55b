module

public import Hilbert16.CauchyGreen.Direct

@[expose] public section

/-! The bounded region of the large-slope estimate (§6.16). The coordinate here
already includes the real shift and the factor κ. No inverse to this coordinate
or choice of component is required. -/

noncomputable section

namespace Hilbert16.CauchyGreen

open Set Complex Filter Topology Maximum Expansion

def region (Ω : Set ℂ) (ψ : ℂ → ℂ) (T : ℝ) :=
  {z ∈ Ω | 0 < (ψ z).re ∧ (ψ z).re < T ∧ |(ψ z).im| < Real.pi / 2}

def closedRegion (Ω : Set ℂ) (ψ : ℂ → ℂ) (T : ℝ) :=
  {z ∈ closure Ω | 0 ≤ (ψ z).re ∧ (ψ z).re ≤ T ∧ |(ψ z).im| ≤ Real.pi / 2}

variable {Ω : Set ℂ} {ψ : ℂ → ℂ} {T : ℝ}

lemma region_open (ho : IsOpen Ω) (hc : ContinuousOn ψ Ω) : IsOpen (region Ω ψ T) := by
  have hg : IsOpen {z : ℂ | 0 < z.re ∧ z.re < T ∧ |z.im| < Real.pi / 2} :=
    (isOpen_lt continuous_const continuous_re).inter
      ((isOpen_lt continuous_re continuous_const).inter (isOpen_lt continuous_im.abs continuous_const))
  exact hc.isOpen_inter_preimage ho hg

lemma region_bounded (hb : LeftBounded Ω) (he : Escapes Ω ψ) : Bornology.IsBounded (region Ω ψ T) := by
  obtain ⟨R, hR⟩ := he T
  exact (hb R).subset fun z hz => ⟨hz.1, lt_of_not_ge fun h => hz.2.2.1.not_ge (hR z hz.1 h)⟩

lemma region_closure (hc : ContinuousOn ψ (closure Ω)) :
    closure (region Ω ψ T) ⊆ closedRegion Ω ψ T := by
  have hg : IsClosed {z : ℂ | 0 ≤ z.re ∧ z.re ≤ T ∧ |z.im| ≤ Real.pi / 2} :=
    (isClosed_le continuous_const continuous_re).inter
      ((isClosed_le continuous_re continuous_const).inter (isClosed_le continuous_im.abs continuous_const))
  refine closure_minimal ?_ (hc.preimage_isClosed_of_isClosed isClosed_closure hg)
  exact fun z hz => ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le⟩

lemma region_frontier (ho : IsOpen Ω) (hc : ContinuousOn ψ (closure Ω))
    {z : ℂ} (hz : z ∈ frontier (region Ω ψ T)) :
    (ψ z).re = 0 ∨ |(ψ z).im| = Real.pi / 2 ∨ (ψ z).re = T ∨ z ∈ frontier Ω := by
  rw [(region_open ho (hc.mono subset_closure)).frontier_eq] at hz
  obtain ⟨h, h₁, h₂, h₃⟩ := region_closure hc hz.1
  rcases h₁.eq_or_lt with he | h₁
  · exact Or.inl he.symm
  rcases h₃.eq_or_lt with he | h₃
  · exact Or.inr (Or.inl he)
  rcases h₂.eq_or_lt with he | h₂
  · exact Or.inr (Or.inr (Or.inl he))
  right; right; right
  rw [ho.frontier_eq]
  exact ⟨h, fun h' => hz.2 ⟨h', h₁, h₂, h₃⟩⟩

lemma direct_mono {L : Level} {z : ℂ} {d d' B B' : ℝ}
    (h : Nonempty (L.Direct z d B)) (hd : d' ≤ d) (hB : B ≤ B') :
    Nonempty (L.Direct z d' B') := by
  obtain ⟨A⟩ := h
  exact ⟨{ A with rate := hd.trans A.rate, uniform := A.uniform.trans (Real.exp_le_exp.mpr hB) }⟩

/-- The three boundary comparisons use respectively the zero charge, the far charge
and the bounded-slope charge at the cutoff. The latter may vary along that line. -/
theorem tube_of_region {L : Level} {z : ℂ} {d C B b w t x y : ℝ}
    (ho : IsOpen Ω) (hw : 0 ≤ w) (hs : ∀ z ∈ Ω, b < z.re ∧ |z.im| < w / 2)
    (hψ : DiffContOnCl ℂ ψ Ω) (he : Escapes Ω ψ)
    (hG : ContDiffOn ℝ 1 L.G Ω) (hc : ContinuousOn L.G (closure Ω))
    (E : Defects Ω L.G) (ht : 0 ≤ t)
    (hcost : ∀ z ∈ region Ω ψ T, ∀ i, z ∈ E.support i → (sinhWeight t ψ z).re ≤ E.cost i z)
    (hzero : ∀ z ∈ closedRegion Ω ψ T, Nonempty (L.Direct z 0 C))
    (hfar : ∀ z ∈ closedRegion Ω ψ T, (ψ z).re = T → Nonempty (L.Direct z (t * Real.exp T) C))
    (hcut : ∀ z ∈ frontier Ω, 0 < (ψ z).re → (ψ z).re < T → |(ψ z).im| < Real.pi / 2 →
      Nonempty (L.Direct z (sinhWeight t ψ z).re C))
    (hz : z ∈ Ω) (hx : 0 < x) (hx' : x ≤ (ψ z).re) (hT : (ψ z).re < T)
    (hy : |(ψ z).im| ≤ y) (hy' : y < Real.pi / 2)
    (hrate : d ≤ t * (Real.sinh x * Real.cos y))
    (hB : Real.exp C + 2 * (correctionConstant * (E.q * E.M) * Real.exp (-b) * (1 + w)) ≤ Real.exp B) :
    Nonempty (L.Tube z d B) := by
  have hb := leftBounded_of_strip fun z hz => ⟨(hs z hz).1.le, (hs z hz).2.le⟩
  have hsub : region Ω ψ T ⊆ Ω := fun _ hh => hh.1
  refine ⟨⟨region Ω ψ T, region_bounded hb he, region_open ho hψ.differentiableOn.continuousOn,
    subset_closure ⟨hz, hx.trans_le hx', hT, hy.trans_lt hy'⟩, b, w, hw, fun _ hv => hs _ hv.1,
    hG.mono hsub, hc.mono (closure_mono hsub), ψ, hψ.mono hsub, t, E.q * E.M,
    mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le, fun u hu => E.weighted hu.1 (hcost u hu),
    C, ?_, ?_, hB⟩⟩
  · intro u hu
    have hv := region_closure hψ.continuousOn (frontier_subset_closure hu)
    by_cases h : (ψ u).re = 0 ∨ |(ψ u).im| = Real.pi / 2
    · rw [sinhWeight_re, sinh_sides _ h, mul_zero]
      exact hzero u hv
    by_cases h' : (ψ u).re = T
    · refine direct_mono (hfar u hv h') ?_ le_rfl
      rw [sinhWeight_re, ← h']
      exact mul_le_mul_of_nonneg_left (sinh_upper hv.2.1) ht
    have hu' := region_frontier ho hψ.continuousOn hu
    exact hcut u (by tauto) (lt_of_le_of_ne hv.2.1 (Ne.symm fun hh => h (.inl hh)))
      (lt_of_le_of_ne hv.2.2.1 h') (lt_of_le_of_ne hv.2.2.2 fun hh => h (.inr hh))
  · rw [sinhWeight_re]
    exact hrate.trans (mul_le_mul_of_nonneg_left (sinh_lower hx hx' hy hy').2 ht)

end Hilbert16.CauchyGreen

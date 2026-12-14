module

public import Hilbert16.Passage.Junction

@[expose] public section

/-! The inner domains and their two angular barriers for every scale,
including the last junction. -/

noncomputable section

namespace Hilbert16.Flags.Layout

open Set Filter Topology Defects

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {i : Fin (n+1)}
  {M A B C U ε p : ℝ}

/-- On the fixed ray the junction weights diverge also for the
slowest scale, with no hypothesis that an adjacent scale exists. -/
lemma junction_tendsto (hv : ∀ u, -B ≤ u → PointRate (L.realPath a b i) u) :
    Tendsto (L.junctionWeight a b i) atTop atTop := by
  let F := rateOf (S := Ici (-B)) (L.realPath a b i) hv
  have ht := (Real.tendsto_exp_atTop.comp ((PointRate.grows hv).atTop_div_const two_pos)).atTop_div_const
    (by norm_num : (0:ℝ)<16)
  refine tendsto_atTop_mono' _ ?_ ht
  filter_upwards [eventually_ge_atTop (-B)] with u hu
  exact (div_le_iff₀ (by norm_num)).mpr ((F.exp_weight hu).trans_eq (mul_comm _ _))

/-- The geometry can be prepared before choosing the junction
parameter from the isolation estimate. -/
theorem Fixed.forward_inner [l.NeBot] (H : L.Fixed M) (i : Fin (n+1)) (hA : M ≤ A) (B Y U : ℝ) :
    ∀ᶠ a in l, ∀ b, L.Holo (B+1) Y b → ∀ p ∈ Icc 2 U,
      L.CollarData a b i ∧
      ∃ P : CauchyGreen.Band, P.f = L.path a b i ∧ P.L = L.sideFn a b i A p ∧
        P.O = envelope (-B) (L.rate a b i) ∧ P.D = P.O ∧ P.b = -B ∧ P.δ = 0 ∧
        ∀ ε ∈ Ioc (0:ℝ) 1, L.GoodLevels a b i B ε (L.innerLevel a b i B ε) ∧
          P.InnerBand (-B) (L.innerLevel a b i B ε) ε := by
  obtain ⟨N,hN⟩ := exists_nat_gt (U+1)
  have hC : Real.pi/2 < 2 := by linarith [Real.pi_lt_four]
  have hA' := H.pos.le.trans hA
  filter_upwards [L.holomorphic_band i B Y U hA' 1 le_rfl,
    L.holomorphic_geometry i B Y U hC hA' one_pos,L.forward_rates (B+1) Y,
    H.forward_strip (B := B+1) (Y := Y) (C := 2) hA hN one_pos i]
    with a hP hgeo hr hstrip b hb p hp
  have hd (u) (hu : -B ≤ u) := (hr b hb u (by linarith) i).1
  have hv := junction_tendsto hd
  have hpos (u) (hu : -B ≤ u) : 0 < L.rate a b i u := by
    unfold rate
    linarith [(hd u hu).large,(hd u hu).lower]
  have h₀ (z : ℂ) (hu : -B ≤ z.re) (hh : |z.im| * L.rate a b i z.re ≤ 2)
      (ht : |(L.path a b i z).im| ≤ Real.pi/2) :
      Real.exp (L.realPath a b i z.re) / 2 * L.cosine a b i z ≤ L.reScale a b i z ∧
        L.reScale a b i z ≤ 2 * Real.exp (L.realPath a b i z.re) * L.cosine a b i z := by
    have hh' := (le_div_iff₀ (hpos _ hu)).mpr hh
    have hs := hstrip b hb _ (by linarith : -(B+1) ≤ z.re) _ hh' (by simpa [phase] using ht)
    simpa only [point_re_im] using hs.amplitude
  have h₁ : L.CollarData a b i := by
    intro ε _
    refine Gluing.eventually_far.mpr ⟨-B,fun z hz hu => ?_⟩
    have hh := h₀ z hu hz.1 hz.2.1
    exact collar_estimate (hpos _ hu) hz hh.1 hh.2
  obtain ⟨P,hf,hL,ho,hD,_,hh,hδ,_⟩ := hP b hb p hp
  refine ⟨h₁,P,hf,hL,ho,hD,hh,hδ,fun ε he => ?_⟩
  have D := (hgeo b hb p hp).good_levels he.1 he.2
  have hu := D.inside (hD.trans ho)
  exact ⟨D,D.inner_band hf (Gluing.eventually_far.mpr ⟨-B,fun z hz _ => hu hz⟩) hv
    (fun z hz => (h₀ z hz.1 (D.short z hz).le (D.sector z hz)).1)⟩

end Hilbert16.Flags.Layout


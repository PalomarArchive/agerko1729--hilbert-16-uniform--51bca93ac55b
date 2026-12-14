module

public import Hilbert16.Flags.PathBand

@[expose] public section

/-!
# Room for the holomorphic adjustments

For a fixed positive gap in the exponents, even the closed
enlargement used for side stability fits strictly inside the
domain with the larger exponent.
-/

open Filter Function Set Complex
open scoped Topology

noncomputable section

namespace Hilbert16.Flags

theorem SideInterval.thick_lower {θ F : ℝ → ℝ} {D W t : ℝ}
    (h : SideInterval θ F D W) (ht : 0 ≤ t) (hv : t ≤ sideHeight F + 8/W) :
    -24 ≤ F t := by
  have hh := hv.trans (h.clearance.2.trans h.good_right.2.2.2).le
  rcases le_total t (sideHeight F) with hlo | hlo
  · have hs := (h.toSideSegment.sign ⟨ht,by simpa only [min_self] using hh⟩).2
    exact (by norm_num : (-24:ℝ) ≤ 0).trans (le_of_not_gt (fun he => (hs.mp he).not_ge hlo))
  have he := (h.decrease h.good_right.2.1.le hh hlo).2
  have hw : 0 < W := by linarith [h.velocity]
  have hd := (le_div_iff₀ hw).mp (show t - sideHeight F ≤ 8/W by linarith)
  linarith only [h.toSideSegment.graph.2,he,hd]

namespace Layout

variable {α β : Type*} {l : Filter α} [l.NeBot] {f : Frame α} {n : ℕ} {L : Layout f l n}
  {g : Filter β} {R : L.Ray g} {i : Fin (n+1)} {w : β → ℝ} {δ : ℝ}

theorem Ray.Smooth.outer_gain (h : R.Smooth) (hw : Width g w (R.D i)) (hb : R.Controlled w i)
    (U C : ℝ) (hd : 0 < δ) :
    ∀ᶠ p in R.sector w i, ∀ K ∈ Icc 2 U, ∀ K' ∈ Icc (K+δ) U, ∀ A A' : ℝ, A' ≤ A →
      C + (sample (R.side i A K) p).re ≤ (sample (R.side i A' K') p).re := by
  have hp : 0 < δ/(1+2*δ) := by positivity
  have hg := ((R.side_margin_grows i U).const_mul_atTop hp).eventually_ge_atTop (max 0 C)
  filter_upwards [h.side_margin hw hb U U,R.sector_fst.eventually hg] with p he hg K hk K' hk' A A' ha
  have hδ : δ ≤ K'-K := by linarith [hk'.1]
  have he := he _ hk _ ⟨by linarith,hk'.2⟩ A A' ha
  obtain ⟨hm,hc⟩ := max_le_iff.mp hg
  have hm := nonneg_of_mul_nonneg_right hm hp
  have hl : δ/(1+2*δ) ≤ (K'-K)/(1+2*(K'-K)) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  linarith only [mul_le_mul_of_nonneg_right hl hm,hc,he]

variable (L) (B M U : ℝ) {A A' : ℝ}

theorem thick_outer_domain (i : Fin (n+1)) (ha : 0 ≤ A') (haa : A' ≤ A) (hd : 0 < δ) :
    ∀ᶠ a in l, ∀ b, L.Holo (B+1) M b → ∀ K ∈ Icc 2 U, ∀ K' ∈ Icc (K+δ) U,
      CauchyGreen.closedTube (-B) (L.sideLevel a b i A K + thickness (L.velocity a b i)) ⊆
        L.domain a b i B 2 A' K' := by
  let R := L.forward (B+1) M
  let w := R.strip i 2
  have h := L.forward_smooth (B+1) M
  have hw := h.width 2 i
  have hb := L.forward_controlled hw
  have hc : Real.pi/2 < 2 := by linarith [Real.pi_lt_four]
  let P := fun a b s => ∀ K ∈ Icc 2 U, ∀ K' ∈ Icc (K+δ) U,
    32 + (L.sideFn a b i A K s).re ≤ (L.sideFn a b i A' K' s).re
  have hp : ∀ᶠ p in R.sector w i, P p.1.1 p.1.2.1.val (point p.1.2.2.val p.2) :=
    (h.outer_gain hw hb U 32 hd).mono fun _ h K hk K' hk' => h K hk K' hk' A A' haa
  filter_upwards [L.holomorphic_geometry i B M U hc (ha.trans haa) one_pos,
    L.holomorphic_geometry i B M U hc ha one_pos,L.forward_band_geometry i B M U (ha.trans haa),
    L.packets_sector B M hp] with a hi ho hb hp b htest K hk K' hk' z hz
  have hi := hi b htest K hk
  have ho := ho b htest K' ⟨by linarith [hk.1,hk'.1],hk'.2⟩
  have hb := hb b htest K hk 1
  obtain ⟨henv,harg,_⟩ := hb.thick_sector hz
  have he := hp b htest z ⟨hz.1,henv.2.le⟩ harg K hk K' hk'
  have hm : -24 ≤ L.sideRe a b i A K z.re |z.im| :=
    (hb.segment _ hz.1).thick_lower (abs_nonneg _) hz.2
  rw [hi.even hz.1 henv.2.le,sideRe,point_re_im] at hm
  have ht := (ho.sign hz.1 (show |z.im| ≤ min 2 2 / L.rate a b i z.re by
    simpa only [min_self] using henv.2.le)).1
  rw [sideRe,point_re_im] at ht
  rw [ho.domain_eq]
  exact ⟨hz.1,ht.mp (by linarith)⟩

end Layout
end Hilbert16.Flags

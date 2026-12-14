module

public import Hilbert16.Realization.Margins

@[expose] public section

/-! Working domains, inner domains, and the fixed collars common to
the transitions in the tree. -/

noncomputable section

open Set Filter Topology

namespace Hilbert16.Gluing

lemma far_re (O : Set ℂ) : Tendsto Complex.re (far O) atTop :=
  tendsto_comap.mono_left inf_le_left

lemma far_mem (O : Set ℂ) : ∀ᶠ z in far O, z ∈ O :=
  (eventually_mem_principal _).filter_mono inf_le_right

lemma far_le {O W : Set ℂ} (h : ∀ᶠ z in far O, z ∈ W) : far O ≤ far W :=
  le_inf inf_le_left (le_principal_iff.mpr h)

lemma far_mono {O W : Set ℂ} (h : O ⊆ W) : far O ≤ far W := far_le ((far_mem O).mono h)

end Hilbert16.Gluing

namespace Hilbert16.Flags.Layout.TestPath

open Gluing

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  (D : L.TestPath a b A B U p drift) {i j : Fin (n+1)} {z : ℂ} {ε : ℝ}

def zone (i : Fin (n+1)) := (D.band i).W
def core (_D : L.TestPath a b A B U p drift) (i : Fin (n+1)) (ε : ℝ) :=
  CauchyGreen.closedTube (-B) (L.innerLevel a b i B ε)

lemma zone_eq (D : L.TestPath a b A B U p) (i) : D.zone i = closedRegion B (L.sideLevel a b i A p) := by
  unfold zone CauchyGreen.Band.W CauchyGreen.widened
  simp only [D.level,D.left,D.zero,zero_div,add_zero]
  rfl

lemma zone_sector (i) : D.zone i ⊆ D.sector i := (D.motion i).sectorial

lemma zone_buffer (D : L.TestPath a b A B U p) (hz : z ∈ D.zone i) : 0 ≤ (L.sideFn a b i A p z).re :=
  ((D.shape i).closed_sector (D.zone_eq i ▸ hz)).2.2

lemma zone_of (hz : z ∈ D.sector i) (ht : 0 ≤ (L.sideFn a b i A p z).re) : z ∈ D.zone i := by
  have hm := (le_div_iff₀ (D.rate_pos _ hz.1)).mpr hz.2.1
  have hh := ((D.shape i).sign hz.1 (v := z.im) (by simpa only [min_self] using hm)).2
  rw [sideRe,point_re_im] at hh
  have hv := le_of_not_gt fun hr => ht.not_gt (hh.mpr hr)
  have hu : (D.band i).b ≤ z.re := (D.left i).trans_le hz.1
  have hf := (D.band i).δ_nonneg
  exact ⟨hu,le_trans ((D.level i).symm ▸ hv)
    (le_add_of_nonneg_right (div_nonneg hf (hf.trans ((D.band i).margin _ hu).1.le)))⟩

lemma zone_iff (D : L.TestPath a b A B U p) (hz : z ∈ D.sector i) :
    z ∈ D.zone i ↔ 0 ≤ (L.sideFn a b i A p z).re := ⟨D.zone_buffer,D.zone_of hz⟩

include D in
lemma levels (i) (he : ε ∈ Ioc (0:ℝ) 1) :
    L.GoodLevels a b i B ε (L.innerLevel a b i B ε) := (D.shape i).good_levels he.1 he.2

lemma core_sector (i) (he : ε ∈ Ioc (0:ℝ) 1) : D.core i ε ⊆ D.sector i :=
  fun z hz => ⟨hz.1,((D.levels i he).short z hz).le,(D.levels i he).sector z hz⟩

lemma core_iff (he : ε ∈ Ioc (0:ℝ) 1) :
    z ∈ D.core i ε ↔ z ∈ D.sector i ∧ ε ≤ D.margin i z := by
  refine ⟨fun hz => ⟨D.core_sector i he hz,(D.levels i he).margin z hz⟩,?_⟩
  rintro ⟨hz,hc⟩
  have hm := (D.shape i).at_height hz.1
  have hr := D.rate_pos i hz.1
  have hh := (le_div_iff₀ hr).mpr hz.2.1
  have he' : 4*ε ≤ L.rate a b i z.re := by linarith [hm.large,he.2]
  have ha := goodAngle_mem he.1 he'
  have ht := (hm.turn.compare ha ⟨abs_nonneg _,hh⟩).1
  rw [(D.shape i).phase_even hz.1 hh,phase,point_re_im] at ht
  refine ⟨hz.1,?_⟩
  rw [innerLevel,max_eq_right hz.1]
  refine ht.mp (le_of_not_gt fun h => ?_)
  have hi := Real.cos_lt_cos_of_nonneg_of_le_pi ha.1.le (hz.2.2.trans (half_le_self Real.pi_pos.le)) h
  rw [Real.cos_abs] at hi
  exact hc.not_gt ((mul_lt_mul_of_pos_left hi hr).trans_eq (goodAngle_bounds he.1 he').2.2)

lemma core_edge (he : ε ∈ Ioc (0:ℝ) 1) (hz : z ∈ D.core i ε)
    (hh : |z.im| = L.innerLevel a b i B ε z.re) : D.margin i z = ε := by
  have hg := (D.shape i).at_height hz.1
  have he' : 4*ε ≤ L.rate a b i z.re := by linarith [hg.large,he.2]
  have ht := (hg.turn.hit (goodAngle_mem he.1 he')).2
  have hu := (le_div_iff₀ (D.rate_pos _ hz.1)).mpr (D.core_sector _ he hz).2.1
  have ha := (D.shape i).phase_even hz.1 hu
  rw [hh,innerLevel,max_eq_right hz.1] at ha
  change L.phase a b i z.re (L.goodLevel a b i ε z.re) = _ at ht
  rw [ht,phase,point_re_im] at ha
  unfold margin cosine
  rw [← Real.cos_abs,← ha]
  exact (goodAngle_bounds he.1 he').2.2

lemma core_nested (hj : j < i) : D.sector i ⊆ D.core j 1 :=
  fun z hz => (D.core_iff ⟨one_pos,le_rfl⟩).mpr ⟨D.sector_mono hj.le hz,
    (le_max_left _ _).trans ((D.strip i z hz).nest _ hj)⟩

lemma core_zone (i) (he : ε ∈ Ioc (0:ℝ) 1) : far (D.core i ε) ≤ far (D.zone i) := by
  refine far_le ?_
  filter_upwards [far_mem _,(D.side_lower i he.1).filter_mono (far_mono (D.core_sector i he))]
    with z hz hl
  obtain ⟨hs,hm⟩ := (D.core_iff he).mp hz
  exact D.zone_of hs ((div_nonneg (D.nonneg hs) two_pos.le).trans (hl hm p D.exponent.1))

lemma collar_core (i) (he : ε ∈ Ioc (0:ℝ) 1) :
    far (L.goodCollar a b i ε) ≤ far (D.core i (ε/2)) := by
  refine far_le (eventually_far.mpr ⟨-B,fun z hz hu => ?_⟩)
  exact (D.core_iff ⟨half_pos he.1,by linarith [he.2]⟩).mpr
    ⟨⟨hu,hz.1,hz.2.1⟩,le_trans (by linarith [he.1]) hz.2.2.1⟩

lemma collar_zone (i) (he : ε ∈ Ioc (0:ℝ) 1) :
    far (L.goodCollar a b i ε) ≤ far (D.zone i) :=
  (D.collar_core i he).trans (D.core_zone i ⟨half_pos he.1,by linarith [he.2]⟩)

lemma zone_nested (hj : j < i) : far (D.zone i) ≤ far (D.zone j) :=
  (far_mono ((D.zone_sector i).trans (D.core_nested hj))).trans (D.core_zone _ ⟨one_pos,le_rfl⟩)

lemma innerBand (i) (he : ε ∈ Ioc (0:ℝ) 1) :
    (D.band i).InnerBand (-B) (L.innerLevel a b i B ε) ε := by
  have h := D.levels i he
  exact h.inner_band (D.log i)
    (((far_mem _).filter_mono (D.core_zone _ he)).mono (D.band i).W_inner) (junction_tendsto (D.rates i))
    (fun z hz => (D.strip i z (D.core_sector i he hz)).amplitude.1)

include D in
lemma collarData (i) : L.CollarData a b i := by
  intro ε _
  refine eventually_far.mpr ⟨-B,fun z hz hu => ?_⟩
  have hh := (D.strip i z ⟨hu,hz.1,hz.2.1⟩).amplitude
  exact collar_estimate (D.rate_pos _ hu) hz hh.1 hh.2

end Hilbert16.Flags.Layout.TestPath

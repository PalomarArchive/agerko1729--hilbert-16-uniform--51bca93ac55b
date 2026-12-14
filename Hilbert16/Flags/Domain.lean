module

public import Hilbert16.Flags.Regularity

@[expose] public section

/-!
# The connected buffered domain

The side is a zero barrier along the entire ray. This identifies
its component even when the original strip extends far beyond
the first right angle and contains other positive regions.
-/

open Filter Set Function Complex
open scoped Topology ComplexConjugate

noncomputable section

namespace Hilbert16.Flags

def region (B : ℝ) (v : ℝ → ℝ) := {s : ℂ | -B ≤ s.re ∧ |s.im| < v s.re}

def closedRegion (B : ℝ) (v : ℝ → ℝ) := {s : ℂ | -B ≤ s.re ∧ |s.im| ≤ v s.re}

theorem region_preconnected {B : ℝ} {v : ℝ → ℝ} (hv : ∀ u, -B ≤ u → 0 < v u)
    (hc : ContinuousOn v (Ici (-B))) : IsPreconnected (region B v) := by
  let X := Ici (-B) ×ˢ Ioo (-1:ℝ) 1
  let f := fun p : ℝ × ℝ => point p.1 (p.2*v p.1)
  have he : f '' X = region B v := by
    ext z
    constructor
    · rintro ⟨⟨u,t⟩,⟨hu,ht⟩,rfl⟩
      have hp := hv u hu
      simp only [region, mem_ofPred_eq, f, point_re, point_im, abs_mul, abs_of_pos hp]
      exact ⟨hu, mul_lt_of_lt_one_left hp (abs_lt.mpr ht)⟩
    rintro ⟨hu,ht⟩
    have hp := hv _ hu
    refine ⟨(z.re,z.im/v z.re), ⟨hu,abs_lt.mp ?_⟩, ?_⟩
    · rw [abs_div, abs_of_pos hp, div_lt_one hp]
      exact ht
    simp [f, hp.ne']
  rw [← he]
  have hf : ContinuousOn (fun p : ℝ × ℝ => v p.1) X :=
    hc.comp continuous_fst.continuousOn fun _ hp => hp.1
  refine (isPreconnected_Ici.prod isPreconnected_Ioo).image f ?_
  exact (continuous_ofReal.comp continuous_fst).continuousOn.add
    ((continuous_ofReal.comp_continuousOn (continuous_snd.continuousOn.mul hf)).mul continuousOn_const)

theorem region_component {B : ℝ} {v : ℝ → ℝ} {X : Set ℂ}
    (hv : ∀ u, -B ≤ u → 0 < v u) (hc : ContinuousOn v (Ici (-B)))
    (hsub : region B v ⊆ X) (hsep : ∀ s ∈ X, -B ≤ s.re ∧ |s.im| ≠ v s.re) :
    connectedComponentIn X (-B : ℝ) = region B v := by
  let b : ℂ := (-B : ℝ)
  have hb : b ∈ region B v := by simpa [region,b] using hv _ le_rfl
  refine Subset.antisymm ?_ ((region_preconnected hv hc).subset_connectedComponentIn hb hsub)
  have hsep' : ∀ s ∈ connectedComponentIn X b, -B ≤ s.re ∧ |s.im| ≠ v s.re :=
    fun s hs => hsep s (connectedComponentIn_subset _ _ hs)
  intro s hs
  refine ⟨(hsep' _ hs).1,lt_of_not_ge fun hge => ?_⟩
  obtain ⟨t,ht,he⟩ := isPreconnected_connectedComponentIn.intermediate_value₂
    (mem_connectedComponentIn (hsub hb)) hs continuous_im.abs.continuousOn
    (hc.comp continuous_re.continuousOn (fun t ht => (hsep' t ht).1)) hb.2.le hge
  exact (hsep' t ht).2 he

namespace Layout

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
  (a : α) (b : Fin (n+1) → ℂ → ℂ) (i : Fin (n+1)) (B C A K ε : ℝ)

def sideLevel (u : ℝ) := sideHeight (L.sideRe a b i A K u)

def goodLevel (u : ℝ) := goodHeight (L.phase a b i u) (L.rate a b i u) ε

def rightLevel (u : ℝ) := rightHeight (L.phase a b i u)

def angularStrip := closedRegion B (fun u => C / L.rate a b i u)

/-- The component in Definition 4.21, with the anchor at the origin. -/
def domain := connectedComponentIn
  (L.angularStrip a b i B C ∩ {s | 0 < (L.sideFn a b i A K s).re}) (-B : ℝ)

/-- One extra unit of backstep supplies neighborhoods at the left endpoint. -/
structure Geometry : Prop where
  segment : ∀ u, -(B+1) ≤ u → SideSegment (L.phase a b i u) (L.sideRe a b i A K u) C (L.rate a b i u) ε
  strip : ∀ u, -(B+1) ≤ u → ∀ v, |v| ≤ C/L.rate a b i u →
    0 < (L.path a b i (point u v)).re ∧ ∀ j ≤ i, AnalyticAt ℂ (L.path a b j) (point u v)
  symmetric : ∀ u, -(B+1) ≤ u → ∀ v, |v| ≤ C/L.rate a b i u →
    ∀ j, L.dep j → b j (conj (point u v)) = conj (b j (point u v))

variable {C A ε}

theorem holomorphic_geometry [l.NeBot] (M U : ℝ)
    (hc : Real.pi/2 < C) (ha : 0 ≤ A) (he : 0 < ε) :
    ∀ᶠ a in l, ∀ b, L.Holo (B+1) M b → ∀ K ∈ Icc 2 U, L.Geometry a b i B C A K ε := by
  filter_upwards [L.holomorphic_strip (B+1) M C i, L.holomorphic_sides (B+1) M hc ha he U i]
    with a hstrip hside b hb K hk
  exact ⟨fun u hu => hside b hb u hu K hk,
    fun u hu v hv => (hstrip b hb u hu v hv).2,
    fun u hu v hv => hb.symmetric _ (hstrip b hb u hu v hv).1⟩

namespace Geometry

variable {L a b i B K} (h : L.Geometry a b i B C A K ε) {u v : ℝ}
include h

theorem at_height (hu : -B ≤ u) :
    SideSegment (L.phase a b i u) (L.sideRe a b i A K u) C (L.rate a b i u) ε :=
  h.segment u (by linarith)

theorem near_height (hu : -B ≤ u) :
    ∀ᶠ x in 𝓝 u, SideSegment (L.phase a b i x) (L.sideRe a b i A K x) C (L.rate a b i x) ε :=
  (eventually_gt_nhds (by linarith : -(B+1) < u)).mono fun x hx => h.segment x hx.le

theorem location (hu : -B ≤ u) :
    0 < L.goodLevel a b i ε u ∧ L.goodLevel a b i ε u < L.sideLevel a b i A K u ∧
      L.sideLevel a b i A K u < L.rightLevel a b i u ∧ L.rightLevel a b i u < min C 2 / L.rate a b i u :=
  let ht := h.at_height hu
  ⟨ht.interval.1,ht.graph.1.1,ht.graph.1.2,ht.interval.2.2⟩

theorem side_pos (hu : -B ≤ u) : 0 < L.sideLevel a b i A K u :=
  (h.location hu).1.trans (h.location hu).2.1

theorem side_lt (hu : -B ≤ u) : L.sideLevel a b i A K u < min C 2 / L.rate a b i u :=
  (h.location hu).2.2.1.trans (h.location hu).2.2.2

theorem rate_analytic (hu : -B ≤ u) : AnalyticAt ℝ (L.rate a b i) u := by
  have ht := (h.at_height hu).turn
  have hp := (h.strip u (by linarith) 0 (by rw [abs_zero]; exact ht.end_pos.le.trans ht.end_le)).2 i le_rfl
  rw [point_zero] at hp
  exact (analytic_re_real hp).deriv

theorem side_analytic (hu : -B ≤ u) : AnalyticAt ℝ (L.sideLevel a b i A K) u := by
  let v := L.sideLevel a b i A K u
  have hv := (h.side_lt hu).le.trans (h.at_height hu).turn.end_le
  have hv' := (abs_of_pos (h.side_pos hu)).trans_le hv
  obtain ⟨hp,hf⟩ := h.strip u (by linarith) v hv'
  have hc := analytic_re (p := (u,v)) (L.sideFn_analytic hf hp A K)
  exact (smooth_side top_ne_bot (h.rate_analytic hu).continuousAt (h.near_height hu)
    hc.contDiffAt).analyticAt

theorem phase_analytic {y : ℝ → ℝ} (hu : -B ≤ u) (hy : ∀ᶠ x in 𝓝 u, y x ∈ Ioc 0 (Real.pi/2))
    (ha : AnalyticAt ℝ y u) :
    AnalyticAt ℝ (fun t => crossing (L.phase a b i t) (y t)) u := by
  let v := crossing (L.phase a b i u) (y u)
  have ht := (h.at_height hu).turn
  have hm := ht.hit_mem hy.self_of_nhds
  have hp := (h.strip u (by linarith) v ((abs_of_nonneg hm.1).trans_le hm.2)).2 i le_rfl
  have hc := analytic_im (p := (u,v)) hp
  exact (smooth_crossing top_ne_bot (h.rate_analytic hu).continuousAt
    ((h.near_height hu).mono fun _ ht => ht.turn) hy hc.contDiffAt ha.contDiffAt).analyticAt

theorem right_analytic (hu : -B ≤ u) : AnalyticAt ℝ (L.rightLevel a b i) u :=
  h.phase_analytic hu (Eventually.of_forall fun _ => rightAngle_mem) analyticAt_const

theorem good_analytic (hu : -B ≤ u) : AnalyticAt ℝ (L.goodLevel a b i ε) u := by
  have hs := h.at_height hu
  have hd := hs.turn.rate
  have hl : -1 < ε / L.rate a b i u := (by norm_num : (-1:ℝ)<0).trans (div_pos hs.epsilon hd)
  have hr : ε / L.rate a b i u < 1 := (div_lt_one hd).mpr (by linarith [hs.large,hs.epsilon])
  refine h.phase_analytic hu ((h.near_height hu).mono fun _ hs => goodAngle_mem hs.epsilon hs.large) ?_
  exact (Real.contDiffAt_arccos hl.ne' hr.ne).analyticAt.comp (x := u)
    (analyticAt_const.div (h.rate_analytic hu) hd.ne')

theorem even (hu : -B ≤ u) (hv : |v| ≤ C/L.rate a b i u) :
    L.sideRe a b i A K u |v| = L.sideRe a b i A K u v := by
  rcases le_total 0 v with he | he
  · rw [abs_of_nonneg he]
  have hu' : -(B+1) ≤ u := by linarith
  rw [abs_of_nonpos he, sideRe, point_neg,
    L.sideFn_conj a (h.symmetric _ hu' _ hv) (h.strip _ hu' _ hv).1, conj_re]

theorem phase_even (hu : -B ≤ u) (hv : |v| ≤ C/L.rate a b i u) :
    L.phase a b i u |v| = |L.phase a b i u v| := by
  have hh := (h.at_height hu).turn.angle_nonneg ⟨abs_nonneg _,hv⟩
  rw [← abs_of_nonneg hh]
  rcases le_total 0 v with he | he
  · rw [abs_of_nonneg he]
  rw [abs_of_nonpos he, phase, point_neg, L.path_conj a (h.symmetric _ (by linarith) _ hv), conj_im,
    abs_neg]

theorem sign (hu : -B ≤ u) (hv : |v| ≤ min C 2/L.rate a b i u) :
    (0 < L.sideRe a b i A K u v ↔ |v| < L.sideLevel a b i A K u) ∧
    (L.sideRe a b i A K u v < 0 ↔ L.sideLevel a b i A K u < |v|) := by
  rw [← h.even hu (hv.trans (h.at_height hu).turn.end_le)]
  exact (h.at_height hu).sign ⟨abs_nonneg _,hv⟩

/-- Equality with the entire component, without restricting the strip constant above. -/
theorem domain_eq : L.domain a b i B C A K = region B (L.sideLevel a b i A K) := by
  refine region_component (fun _ hu => h.side_pos hu)
    (fun _ hu => (h.side_analytic hu).continuousAt.continuousWithinAt) ?_ ?_
  · rintro z ⟨hu,hv⟩
    have hh := (hv.trans (h.side_lt hu)).le
    have hp := (h.sign hu hh).1.mpr hv
    rw [sideRe, point_re_im] at hp
    exact ⟨⟨hu,hh.trans (h.at_height hu).turn.end_le⟩,hp⟩
  rintro z ⟨⟨hu,_⟩,hp⟩
  refine ⟨hu, fun he => ?_⟩
  have hh := (h.sign hu (he.trans_le (h.side_lt hu).le)).1
  rw [sideRe,point_re_im] at hh
  exact (hh.mp hp).ne he

theorem closed_sector {s : ℂ} (hs : s ∈ closedRegion B (L.sideLevel a b i A K)) :
    s ∈ L.angularStrip a b i B C ∧ |(L.path a b i s).im| < Real.pi/2 ∧
      0 ≤ (L.sideFn a b i A K s).re := by
  obtain ⟨hu,hv⟩ := hs
  have ht := h.at_height hu
  have he := hv.trans (h.side_lt hu).le
  have he' := he.trans ht.turn.end_le
  have hh := (ht.turn.compare rightAngle_mem ⟨abs_nonneg _,he'⟩).2.mpr
    (hv.trans_lt (h.location hu).2.2.1)
  rw [h.phase_even hu he',phase,point_re_im] at hh
  have hp := (h.sign hu he).2
  rw [sideRe,point_re_im] at hp
  exact ⟨⟨hu,he'⟩,hh,le_of_not_gt fun h => (hp.mp h).not_ge hv⟩

theorem closure_subset : closure (L.domain a b i B C A K) ⊆ closedRegion B (L.sideLevel a b i A K) := by
  rw [h.domain_eq]
  have he : IsClosed {z : ℂ | -B ≤ z.re} := isClosed_le continuous_const continuous_re
  have hh : ContinuousOn (fun s : ℂ => L.sideLevel a b i A K s.re) {s | -B ≤ s.re} :=
    fun s hs => ((h.side_analytic hs).continuousAt.comp continuous_re.continuousAt).continuousWithinAt
  have hc : IsClosed (closedRegion B (L.sideLevel a b i A K)) :=
    he.isClosed_le continuous_im.abs.continuousOn hh
  exact closure_minimal (fun _ hs => ⟨hs.1,hs.2.le⟩) hc

end Geometry

/-- Lemma 4.24(iv), including the left edge and the sides. -/
theorem outer_domain [l.NeBot] (M U : ℝ) {A' : ℝ}
    (hc : Real.pi/2 < C) (ha : 0 ≤ A') (haa : A' ≤ A) :
    ∀ᶠ a in l, ∀ b, L.Holo (B+1) M b → ∀ K ∈ Icc 2 U, ∀ K' ∈ Ioc K U,
      closure (L.domain a b i B C A K) ⊆ L.domain a b i B C A' K' := by
  have hs := L.forward_smooth (B+1) M
  have hw := hs.width C i
  have hb := L.forward_controlled hw
  have he := (hs.side_margin hw hb U U).and (hs.correction_buffer hw hb U)
  have hu := L.packets_iff.mp (slab_iff.mp (eventually_inf_principal.mp he))
  filter_upwards [hu,L.holomorphic_geometry i B M U hc (ha.trans haa) one_pos,
    L.holomorphic_geometry i B M U hc ha one_pos] with a hu hin hout b hb K hk K' hk' z hz
  have hi := hin b hb K hk
  have ho := hout b hb K' ⟨hk.1.trans hk'.1.le,hk'.2⟩
  have hm := hi.closure_subset hz
  obtain ⟨ht,hp,hr⟩ := hi.closed_sector hm
  have hB : -(B+1) ≤ z.re := by linarith [hm.1]
  have hp' : |(L.path a b i (point z.re z.im)).im| ≤ Real.pi/2 := by simpa using hp.le
  obtain ⟨hh,hbuf⟩ := hu b hb z.re hB z.im ht.2 hp'
  have hd : 0 < K'-K := sub_pos.mpr hk'.1
  have hq : 0 < (K'-K)/(1+2*(K'-K)) := by positivity
  have hg := hh K hk K' ⟨hk'.1.le,hk'.2⟩ A A' haa
  have hh' : 0 ≤ L.sideRe a b i A K z.re z.im := by simpa [sideRe] using hr
  have hh'' : 0 < L.sideRe a b i A' K' z.re z.im :=
    (add_pos_of_pos_of_nonneg (mul_pos hq (hbuf K hk).1) hh').trans_le hg
  rw [ho.domain_eq]
  exact ⟨hm.1, (ho.sign hm.1 (hm.2.trans (hi.side_lt hm.1).le)).1.mp hh''⟩

end Layout
end Hilbert16.Flags

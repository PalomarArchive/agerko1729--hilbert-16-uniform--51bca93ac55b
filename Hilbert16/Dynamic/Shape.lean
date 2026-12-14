module

public import Hilbert16.Passage.Heights

@[expose] public section

/-! Vertical geometry and existence of good contours for a path that is only
once continuously differentiable off the real ray. -/

open Filter Set Function Complex
open scoped Topology ComplexConjugate

noncomputable section

namespace Hilbert16.Flags.Layout
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
  (a : α) (b : Fin (n+1) → ℂ → ℂ) (i : Fin (n+1)) (B C A K ε : ℝ)

/-- One extra unit of backstep supplies neighborhoods at the left endpoint. -/
structure ShapeGeometry : Prop where
  segment : ∀ u, -(B+1) ≤ u → SideSegment (L.phase a b i u) (L.sideRe a b i A K u) C (L.rate a b i u) ε
  strip : ∀ u, -(B+1) ≤ u → ∀ v, |v| ≤ C/L.rate a b i u →
    0 < (L.path a b i (point u v)).re ∧ ∀ j ≤ i, ContDiffAt ℝ 1 (L.path a b j) (point u v)
  symmetric : ∀ u, -(B+1) ≤ u → ∀ v, |v| ≤ C/L.rate a b i u →
    ∀ j, L.dep j → b j (conj (point u v)) = conj (b j (point u v))
  rate : ∀ u, -B ≤ u → ContDiffAt ℝ 1 (L.rate a b i) u

variable {L a b i B C A K ε}

theorem Geometry.shape (h : L.Geometry a b i B C A K ε) : L.ShapeGeometry a b i B C A K ε :=
  ⟨h.segment, fun u hu v hv => ⟨(h.strip u hu v hv).1,
    fun j hj => (((h.strip u hu v hv).2 j hj).restrictScalars (𝕜 := ℝ)).contDiffAt⟩,
    h.symmetric, fun _ hu => (h.rate_analytic hu).contDiffAt⟩

namespace ShapeGeometry
variable (h : L.ShapeGeometry a b i B C A K ε) {u v : ℝ}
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

theorem phase_smooth {y : ℝ → ℝ} (hu : -B ≤ u) (hy : ∀ᶠ x in 𝓝 u, y x ∈ Ioc 0 (Real.pi/2))
    (ha : ContDiffAt ℝ 1 y u) : ContDiffAt ℝ 1 (fun t => crossing (L.phase a b i t) (y t)) u := by
  let v := crossing (L.phase a b i u) (y u)
  have ht := (h.at_height hu).turn
  have hm := ht.hit_mem hy.self_of_nhds
  have hp := (h.strip u (by linarith) v ((abs_of_nonneg hm.1).trans_le hm.2)).2 i le_rfl
  have hc : ContDiffAt ℝ 1 (uncurry (L.phase a b i)) (u,v) :=
    imCLM.contDiff.contDiffAt.comp (u,v) (hp.comp (u,v) (analytic_point _).contDiffAt)
  exact smooth_crossing one_ne_zero (h.rate _ hu).continuousAt
    ((h.near_height hu).mono fun _ ht => ht.turn) hy hc ha

end ShapeGeometry

namespace ShapeGeometry
variable {δ : ℝ}
variable (h : L.ShapeGeometry a b i B C A K δ) (he : 0 < ε) (hle : ε ≤ δ)
include h he hle

lemma small_smooth {u : ℝ} (hu : -B ≤ u) : ContDiffAt ℝ 1 (L.goodLevel a b i ε) u := by
  have hs := h.at_height hu
  have hd := hs.turn.rate
  have hl : -1 < ε / L.rate a b i u := (by norm_num : (-1:ℝ)<0).trans (div_pos he hd)
  have hr : ε / L.rate a b i u < 1 := (div_lt_one hd).mpr (by linarith [hs.large])
  refine h.phase_smooth hu ((h.near_height hu).mono fun _ ht => goodAngle_mem he (by linarith [ht.large])) ?_
  exact (Real.contDiffAt_arccos hl.ne' hr.ne).comp u
    (contDiffAt_const.div (h.rate _ hu) hd.ne')

lemma good_levels : L.GoodLevels a b i B ε (L.innerLevel a b i B ε) := by
  have hv {u : ℝ} (hu : -B ≤ u) : L.innerLevel a b i B ε u = L.goodLevel a b i ε u := by
    rw [innerLevel,max_eq_right hu]
  have h₁ (u) (hu : -B ≤ u) : 4*ε ≤ L.rate a b i u := by linarith [(h.at_height hu).large]
  have ht (u) (hu : -B ≤ u) := (h.at_height hu).turn.hit (goodAngle_mem he (h₁ _ hu))
  have h₂ (z : ℂ) (hz : z ∈ CauchyGreen.closedTube (-B) (L.innerLevel a b i B ε)) :
      |z.im| * L.rate a b i z.re < 2 ∧ |(L.path a b i z).im| ≤ Real.pi/2 ∧
      ε ≤ L.rate a b i z.re * L.cosine a b i z ∧
      (|z.im| = L.innerLevel a b i B ε z.re → L.rate a b i z.re * L.cosine a b i z = ε) := by
    obtain ⟨hu,hz⟩ := hz
    rw [hv hu] at hz
    have hm := (h.at_height hu).turn
    have hr := hm.rate
    have hs := hz.trans_lt (ht _ hu).1.2
    have hs' := hs.le.trans hm.end_le
    have ha := (hm.compare (goodAngle_mem he (h₁ _ hu)) ⟨abs_nonneg _,hs'⟩).1.mpr hz
    have hp : L.phase a b i z.re |z.im| = |(L.path a b i z).im| := by
      rw [h.phase_even hu hs',phase,point_re_im]
    rw [hp] at ha
    have hg := goodAngle_bounds he (h₁ _ hu)
    have hh := ha.trans hg.2.1.le
    have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (hg.2.1.le.trans
      (half_le_self Real.pi_pos.le)) ha
    rw [Real.cos_abs] at hc
    refine ⟨((lt_div_iff₀ hr).mp hs).trans_le (min_le_right _ _),hh,
      hg.2.2.symm.trans_le (mul_le_mul_of_nonneg_left hc hr.le),fun heq => ?_⟩
    have hl : |(L.path a b i z).im| = goodAngle (L.rate a b i z.re) ε := by
      rw [← hp,heq,hv hu]
      exact (ht _ hu).2
    unfold cosine
    rw [← Real.cos_abs,hl,hg.2.2]
  refine ⟨he,?_,fun u hu => (hv hu).symm ▸ (ht _ hu).1.1,fun _ hu => (h.at_height hu).turn.rate,
    fun z hz => (h₂ z hz).1,fun z hz => (h₂ z hz).2.1,fun z hz => (h₂ z hz).2.2.1,?_⟩
  · exact continuous_iff_continuousAt.mpr fun u =>
      (h.small_smooth he hle (le_max_left (-B) u)).continuousAt.comp
        (continuous_const.max continuous_id).continuousAt
  intro z hz heq
  obtain ⟨hs,hp,_,hh⟩ := h₂ z hz
  exact ⟨hs.le,hp,by linarith [hh heq],by linarith [hh heq]⟩

end ShapeGeometry
end Hilbert16.Flags.Layout

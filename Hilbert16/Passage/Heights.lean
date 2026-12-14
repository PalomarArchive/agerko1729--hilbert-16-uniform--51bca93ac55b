module

public import Hilbert16.Passage.Paths
public import Hilbert16.CauchyGreen.Junction

@[expose] public section

/-! Inner domains at arbitrary sufficiently small junction parameters.
The regularity threshold for the path does not depend on that parameter. -/

noncomputable section

namespace Hilbert16.Flags.Layout

open Filter Set Topology

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {i : Fin (n+1)}
  {A B C K ε δ : ℝ} {z : ℂ}

/-- Geometry of a closed inner band. It uses the uncorrected collar,
even for the holomorphic proxies. -/
structure GoodLevels (L : Layout f l n) (a : α) (b : Fin (n+1) → ℂ → ℂ)
    (i : Fin (n+1)) (B ε : ℝ) (v : ℝ → ℝ) : Prop where
  epsilon : 0 < ε
  continuous : Continuous v
  pos : ∀ u, -B ≤ u → 0 < v u
  rate : ∀ u, -B ≤ u → 0 < L.rate a b i u
  short : ∀ z ∈ CauchyGreen.closedTube (-B) v, |z.im| * L.rate a b i z.re < 2
  sector : ∀ z ∈ CauchyGreen.closedTube (-B) v, |(L.path a b i z).im| ≤ Real.pi/2
  margin : ∀ z ∈ CauchyGreen.closedTube (-B) v, ε ≤ L.rate a b i z.re * L.cosine a b i z
  edge : ∀ z ∈ CauchyGreen.closedTube (-B) v, |z.im| = v z.re → z ∈ L.goodCollar a b i ε

def innerLevel (L : Layout f l n) (a : α) (b : Fin (n+1) → ℂ → ℂ)
    (i : Fin (n+1)) (B ε u : ℝ) := L.goodLevel a b i ε (max (-B) u)

namespace Geometry
variable (h : L.Geometry a b i B C A K δ) (he : 0 < ε) (hle : ε ≤ δ)
include h he hle

lemma small_analytic {u : ℝ} (hu : -B ≤ u) : AnalyticAt ℝ (L.goodLevel a b i ε) u := by
  have hs := h.at_height hu
  have hd := hs.turn.rate
  have hl : -1 < ε / L.rate a b i u := (by norm_num : (-1:ℝ)<0).trans (div_pos he hd)
  have hr : ε / L.rate a b i u < 1 := (div_lt_one hd).mpr (by linarith [hs.large])
  refine h.phase_analytic hu ((h.near_height hu).mono fun _ ht => goodAngle_mem he (by linarith [ht.large])) ?_
  exact (Real.contDiffAt_arccos hl.ne' hr.ne).analyticAt.comp (x := u)
    (analyticAt_const.div (h.rate_analytic hu) hd.ne')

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
      (h.small_analytic he hle (le_max_left (-B) u)).continuousAt.comp
        (continuous_const.max continuous_id).continuousAt
  intro z hz heq
  obtain ⟨hs,hp,_,hh⟩ := h₂ z hz
  exact ⟨hs.le,hp,by linarith [hh heq],by linarith [hh heq]⟩

end Geometry
end Hilbert16.Flags.Layout


module

public import Hilbert16.Flags.Drifting.Band

@[expose] public section

/-! The positive side of a drifting test is separated from the
outer edge of the angular strip. -/

noncomputable section
open Filter Function Set Complex Topology
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ}
  {i : Fin (n+1)} {B A K : ℝ} {z : ℂ}
namespace BandScope
variable (h : L.BandScope a b i B A K)
include h

lemma closure_envelope : closure (envelope (-B) (L.rate a b i)) ⊆ L.angularStrip a b i (B+1) 2 := by
  let c := fun u => 2/L.rate a b i (max (-(B+1)) u)
  have hc : Continuous c := by
    refine continuous_iff_continuousAt.mpr fun u => ?_
    have ht := le_max_left (-(B+1)) u
    exact continuousAt_const.div ((h.rate _ ht).continuousAt.comp
      (continuous_const.max continuous_id).continuousAt) (by linarith [h.large ht])
  have hg : L.angularStrip a b i (B+1) 2 = {z | -(B+1) ≤ z.re} ∩ {z | |z.im| ≤ c z.re} := by
    ext z
    change (_ ∧ _) ↔ (_ ∧ _)
    refine and_congr_right fun hz => ?_
    simp only [mem_ofPred_eq,c,max_eq_right hz]
  refine closure_minimal envelope_closed ?_
  rw [hg]
  exact (isClosed_le continuous_const continuous_re).inter (isClosed_le continuous_im.abs (hc.comp continuous_re))

lemma symmetric_values (hz : z ∈ L.angularStrip a b i (B+1) 2) :
    |(L.path a b i z).im| = L.phase a b i z.re |z.im| ∧
    (L.sideFn a b i A K z).re = L.sideRe a b i A K z.re |z.im| := by
  have hv := (h.interval z.re hz.1).turn.angle_nonneg ⟨abs_nonneg _,hz.2⟩
  rcases le_total 0 z.im with he|he
  · simp only [abs_of_nonneg he,phase,sideRe,point_re_im] at hv ⊢
    exact ⟨abs_of_nonneg hv,True.intro⟩
  obtain ⟨hf,hs⟩ := h.symm z hz
  simp only [abs_of_nonpos he,phase,sideRe,point_neg,point_re_im,hf,hs,conj_im,conj_re] at hv ⊢
  exact ⟨abs_of_nonpos (neg_nonneg.mp hv),True.intro⟩

lemma sector (hz : z ∈ L.angularStrip a b i (B+1) 2) (ht : 0 ≤ (L.sideFn a b i A K z).re) :
    |(L.path a b i z).im| < Real.pi/2 ∧ |z.im| < 2/L.rate a b i z.re := by
  have hi := h.interval z.re hz.1
  obtain ⟨hp,hs⟩ := h.symmetric_values hz
  rw [hs] at ht
  have hlt : |z.im| < sideHeight (L.sideRe a b i A K z.re) + 8/L.velocity a b i z.re :=
    lt_of_not_ge fun he => by linarith [hi.above_margin he hz.2]
  have hv := hlt.trans hi.clearance.2
  exact ⟨hp.trans_lt ((hi.turn.compare rightAngle_mem ⟨abs_nonneg _,hz.2⟩).2.mpr hv),
    hv.trans hi.good_right.2.2.2⟩

lemma thick_lower
    (hz : z ∈ CauchyGreen.closedTube (-B) (L.sideLevel a b i A K + thickness (L.velocity a b i))) :
    -24 ≤ (L.sideFn a b i A K z).re := by
  obtain ⟨henv,_,_⟩ := (h.geometry le_rfl).thick_sector hz
  rw [(h.symmetric_values (envelope_closed henv)).2]
  exact (h.interval _ (by linarith [hz.1])).thick_lower (abs_nonneg _) hz.2

end BandScope
variable (L i B) (W Y : ℝ) {p q : ℝ}

theorem drift_buffer [l.NeBot] (hW : 2 ≤ W) (hA : 0 ≤ A) (hp : 2 ≤ p) (hq : p < q) :
    ∀ᶠ a in l, ∀ b, L.Drifting a b (B+1) W Y →
      ∀ z ∈ CauchyGreen.closedTube (-B) (L.sideLevel a b i A p + thickness (L.velocity a b i)),
        8 ≤ (L.sideFn a b i A q z).re := by
  let R := L.driftRay (B+1) W Y
  have h := L.drift_smooth (B+1) W Y
  have hw := h.width 2 i
  have hb := (L.drift_cover (B := B+1) (Y := Y) hW i).controlled i
  have hg := h.outer_gain hw hb q 32 (sub_pos.mpr hq)
  have hm := L.driftPackets_iff.mp (slab_iff.mp (eventually_inf_principal.mp hg))
  filter_upwards [L.drift_scope i B W Y q hW hA,hm] with a hf hm b hb z hz
  have hf := hf b hb p ⟨hp,hq.le⟩
  obtain ⟨henv,harg,_⟩ := (hf.geometry le_rfl).thick_sector hz
  have he : |(L.path a b i (point z.re z.im)).im| ≤ Real.pi/2 := by simpa using harg
  have ht := hm b hb _ (envelope_closed henv).1 z.im henv.2.le he p ⟨hp,hq.le⟩ q ⟨by linarith,le_rfl⟩ A A le_rfl
  change 32 + (L.sideFn a b i A p (point z.re z.im)).re ≤ (L.sideFn a b i A q (point z.re z.im)).re at ht
  rw [point_re_im] at ht
  linarith [hf.thick_lower hz]

end Hilbert16.Flags.Layout

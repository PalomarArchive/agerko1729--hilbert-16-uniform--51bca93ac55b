module

public import Hilbert16.Flags.Drifting.Envelope
public import Hilbert16.CauchyGreen.Adjustment

@[expose] public section

/-! Localizing both adjustments with the next outer side. -/

noncomputable section
open Filter Function Set Complex Topology
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) (a : α) (b : Fin (n+1) → ℂ → ℂ)
  (i : Fin (n+1)) (B A q : ℝ)

def leftMask (B : ℝ) (z : ℂ) : ℝ := 2*(z.re+B)+3/2

def flank (z : ℂ) := (L.sideFn a b i A q z).re

abbrev bandOuter := envelope (-B) (L.rate a b i)
def bandInner := {z ∈ L.bandOuter a b i B | 1 < leftMask B z ∧ 1 < L.flank a b i A q z}
def bandMask := CauchyGreen.cutoff (L.bandOuter a b i B) (leftMask B) (L.flank a b i A q)

lemma smooth_leftMask (k : ℕ) : ContDiff ℝ k (leftMask B) :=
  (contDiff_const.mul (reCLM.contDiff.add contDiff_const)).add contDiff_const

namespace BandScope
variable {L a b i B A q} (h : L.BandScope a b i B A q) {z : ℂ}
include h

lemma flank_regular (hz : z ∈ L.angularStrip a b i (B+1) 2) :
    ContDiffAt ℝ 1 (L.flank a b i A q) z :=
  reCLM.contDiff.contDiffAt.comp z ((h.regular z hz).2.of_le (by norm_num))

lemma inner_open : IsOpen (L.bandInner a b i B A q) := by
  refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
  have hg := (h.geometry le_rfl).env_open
  exact (hg.eventually_mem hz.1).and (((smooth_leftMask B 1).continuous.continuousAt.eventually
    (lt_mem_nhds hz.2.1)).and ((h.flank_regular (envelope_closed hz.1)).continuousAt.eventually
    (lt_mem_nhds hz.2.2)))

lemma mask_support : tsupport (L.bandMask a b i B A q) ⊆ L.bandOuter a b i B := by
  have hg := (h.geometry le_rfl).env_open
  refine CauchyGreen.cutoff_support hg (smooth_leftMask B 1).continuous.continuousOn
    (fun z hz => (h.flank_regular (h.closure_envelope hz)).continuousAt.continuousWithinAt) ?_
  intro z hz
  rw [hg.frontier_eq] at hz
  rcases lt_or_ge (leftMask B z) 0 with hl|hl
  · exact .inl hl
  right
  refine lt_of_not_ge fun hs => hz.2 ⟨?_,(h.sector (h.closure_envelope hz.1) hs).2⟩
  unfold leftMask at hl
  linarith

lemma mask_smooth : ContDiff ℝ 1 (L.bandMask a b i B A q) :=
  CauchyGreen.cutoff_smooth (h.geometry le_rfl).env_open (smooth_leftMask B 1).contDiffOn
    (fun _ hz => (h.flank_regular (envelope_closed hz)).contDiffWithinAt) h.mask_support

lemma mask_symm (z : ℂ) : L.bandMask a b i B A q (conjCLE z) = L.bandMask a b i B A q z := by
  refine CauchyGreen.cutoff_conj BandGeometry.env_sym (fun _ _ => rfl) ?_ z
  intro w hw
  exact (congrArg Complex.re (h.symm w (envelope_closed hw)).2).trans (conj_re _)

lemma mask_vanish (hz : z ∈ L.bandOuter a b i B) (hs : L.flank a b i A q z < 0) :
    L.bandMask a b i B A q =ᶠ[𝓝 z] 0 := by
  filter_upwards [(h.geometry le_rfl).env_open.mem_nhds hz,
    (h.flank_regular (envelope_closed hz)).continuousAt.eventually (gt_mem_nhds hs)] with w hw hs
  rw [bandMask,CauchyGreen.cutoff_eq hw,Real.smoothTransition.zero_of_nonpos hs.le,mul_zero,Pi.zero_apply]

omit h in
lemma mask_one (hz : z ∈ L.bandInner a b i B A q) : L.bandMask a b i B A q z = 1 :=
  CauchyGreen.cutoff_eq_one hz.1 hz.2.1.le hz.2.2.le

variable {p : ℝ}
lemma thick_inner {t : ℝ} (ht : 1 < t)
    (hg : ∀ z ∈ CauchyGreen.closedTube (-B) (L.sideLevel a b i A q + thickness (L.velocity a b i)),
      t ≤ (L.sideFn a b i A p z).re) :
    CauchyGreen.closedTube (-B) (L.sideLevel a b i A q + thickness (L.velocity a b i)) ⊆
      L.bandInner a b i B A p := by
  intro z hz
  exact ⟨((h.geometry le_rfl).thick_sector hz).1,by unfold leftMask; linarith [hz.1],ht.trans_le (hg z hz)⟩

end BandScope
end Hilbert16.Flags.Layout

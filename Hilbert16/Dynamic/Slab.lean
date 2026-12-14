module

public import Hilbert16.Passage

@[expose] public section

/-! Correction of the logarithm on the wide slab used by the
large-slope maximum argument. No estimate of its derivative defect is
needed beyond the sup bound on the slab. -/

noncomputable section

namespace Hilbert16.Flags.Layout

open Filter Set Complex Topology

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {B W K : ℝ}
  {i : Fin (n+1)}

/-- An extra unit at both ends of the scaled strip ensures that the
closed test window is strictly inside the domain of the correction. -/
theorem slab_of_defect (hW : 0 < W) (hK : 0 ≤ K)
    (hsmall : Maximum.correctionConstant * K * Real.exp (B+1) * (1+2*(W+1)) ≤ 1/2)
    (hprev : ∀ u, -B ≤ u → 0 < L.rate a b (prev i) u)
    (hangle : ∀ z : ℂ, -B ≤ z.re → 4*|z.im| * L.rate a b (prev i) z.re ≤ 1 →
      |(L.path a b (prev i) z).im| ≤ 1/2)
    (hr : ∀ u, -(B+1) ≤ u → 1 ≤ L.rate a b i u ∧ ContinuousAt (L.rate a b i) u)
    (h : ∀ z ∈ L.angularStrip a b i (B+1) (W+1), ContDiffAt ℝ 1 (L.path a b i) z ∧
      ‖CauchyGreen.dbar (L.path a b i) z‖ ≤ K*Real.exp (-z.re))
    (hlin : ∀ z ∈ L.angularStrip a b i B W, |(L.path a b i z).re - L.realPath a b i z.re| ≤ 1/2 ∧
      |(L.path a b i z).im - z.im*L.rate a b i z.re| ≤ 1/2) :
    ∃ ψ, L.SlabData a b i (envelope (-B) (L.rate a b (prev i))) ψ (-B) W := by
  let v := fun u => (W+1)/L.rate a b i (max (-(B+1)) u)
  have hv : Continuous v := by
    refine continuous_iff_continuousAt.mpr fun u => ?_
    obtain ⟨hp,hc⟩ := hr _ (le_max_left (-(B+1)) u)
    exact continuousAt_const.div (hc.comp (continuous_const.max continuous_id).continuousAt)
      (ne_of_gt (zero_lt_one.trans_le hp))
  let Ω := CauchyGreen.tube (-(B+1)) v
  have ho : IsOpen Ω := CauchyGreen.tube_isOpen hv
  have ha : closure Ω ⊆ L.angularStrip a b i (B+1) (W+1) := by
    rw [show closure Ω = CauchyGreen.closedTube (-(B+1)) v from CauchyGreen.closure_tube hv
      (fun u _ => div_pos (by linarith) (zero_lt_one.trans_le (hr _ (le_max_left _ u)).1))]
    rintro z ⟨hu,hz⟩
    exact ⟨hu,by simpa only [v,max_eq_right hu] using hz⟩
  have hf (z : ℂ) (hz : z ∈ Ω) := h z (ha (subset_closure hz))
  have hs (z : ℂ) (hz : z ∈ Ω) : -(B+1) < z.re ∧ |z.im| < 2*(W+1)/2 := by
    refine ⟨hz.1,lt_of_lt_of_le hz.2 ?_⟩
    rw [show 2*(W+1)/2=W+1 by ring]
    exact div_le_self (by linarith) (hr _ (le_max_left _ _)).1
  obtain ⟨ψ,hψ,he⟩ := Maximum.correction.on_strip Maximum.correctionConstant_nonneg ho
    (by positivity) hs (fun _ hz => (hf _ hz).1.contDiffWithinAt)
    (fun _ hz => (h _ (ha hz)).1.continuousAt.continuousWithinAt) hK (fun _ hz => (hf _ hz).2)
  refine ⟨ψ,fun z hu hz => ⟨by linarith,(lt_div_iff₀ (hprev _ hu)).mpr hz⟩,hangle,?_⟩
  intro z hu hh
  have hl : -(B+1) < z.re := by linarith
  have hp := zero_lt_one.trans_le (hr _ hl.le).1
  have hz : z ∈ Ω := ⟨hl,by unfold v; rw [max_eq_right hl.le,lt_div_iff₀ hp]; linarith⟩
  have ht := hlin z ⟨hu,(le_div_iff₀ hp).mpr hh⟩
  have ht' := he z
  rw [neg_neg] at ht'
  have hd := ht'.trans hsmall
  have h₁ := abs_le.mp ((abs_re_le_norm _).trans hd)
  have h₂ := abs_le.mp ((abs_im_le_norm _).trans hd)
  rw [sub_re] at h₁
  rw [sub_im] at h₂
  exact ⟨(hψ.1 z hz).differentiableAt (ho.mem_nhds hz),
    abs_le.mpr ⟨by linarith [(abs_le.mp ht.1).1],by linarith [(abs_le.mp ht.1).2]⟩,
    abs_le.mpr ⟨by linarith [(abs_le.mp ht.2).1],by linarith [(abs_le.mp ht.2).2]⟩⟩

end Hilbert16.Flags.Layout

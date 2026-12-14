module

public import Hilbert16.Flags.Variations.Displacement

@[expose] public section

/-! Translating the center of a disc can change the reference
height by a bounded amount without changing any jet orders. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.TrialSegment
open Implicit
variable {α κ X : Type} {l : Filter κ} {m : Filter (κ × ℂ)} {Z W : κ → ℂ}
  {γ : κ → ℂ → X} {f : X → ℂ} {v : (X → ℂ) → X → ℂ} {S : Set (X → ℂ)} {a : ℝ}

def NearPhase (l : Filter κ) (Z W : κ→ℂ) := ∃ C,∀ᶠ x in l,|(W x).re-(Z x).re|≤ C

namespace NearPhase

theorem symm (h : NearPhase l Z W) : NearPhase l W Z := by
  obtain ⟨C,h⟩ := h
  exact ⟨C,h.mono fun _ h => (abs_sub_comm ..).le.trans h⟩

theorem pull (h : NearPhase l Z W) {e : Filter α} {g : α→κ} (hg : Tendsto g e l) :
    NearPhase e (Z ∘ g) (W ∘ g) := ⟨_,hg.eventually h.choose_spec⟩

theorem large (h : NearPhase l Z W) (hz : Tendsto (Complex.re ∘ Z) l atTop) :
    Tendsto (Complex.re ∘ W) l atTop := by
  obtain ⟨C,h⟩ := h
  refine tendsto_atTop.mpr fun d => ?_
  filter_upwards [h,hz.eventually_ge_atTop (d+C)] with x hx hd
  simp only [comp_apply] at hd ⊢
  linarith [neg_le_of_abs_le hx]

theorem rate (h : NearPhase l Z W) (hz : Tendsto (Complex.re ∘ Z) l atTop) {g : κ→ℂ}
    (hg : Rate l (Complex.re ∘ Z) a g) : Rate l (Complex.re ∘ W) a g := by
  obtain ⟨C,h⟩ := h
  intro b hb
  obtain ⟨c,hc,hc'⟩ := exists_between hb
  filter_upwards [hg c hc',h,(hz.const_mul_atTop (sub_pos.mpr hc)).eventually_ge_atTop (|b| *C)] with x hx hy ht
  apply hx.trans
  apply Real.exp_le_exp.mpr
  have hs : b*((W x).re-(Z x).re) ≤ |b| *C := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul];exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)
  simp only [comp_apply] at ht ⊢
  linarith

theorem action (h : NearPhase l Z W) (hz : Tendsto (Complex.re ∘ Z) l atTop) (hm : Tendsto Prod.fst m l)
    (ha : DiscActions m Z γ v S) : DiscActions m W γ v S := by
  have hp := h.pull hm
  have hv := hz.comp hm
  refine ⟨ha.stable,fun g hg => ⟨(ha.step g hg).smooth,?_⟩,?_⟩
  · exact fun d hd a => hp.rate hv ((ha.step _ hg).defect d hd a)
  intro g hg
  obtain ⟨b,hb⟩ := ha.priced g hg
  exact ⟨b,hp.rate hv hb⟩

end NearPhase
end Hilbert16.Flags.TrialSegment

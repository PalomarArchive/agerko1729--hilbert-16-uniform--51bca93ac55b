module

public import Hilbert16.Flags.Variations.Actions

@[expose] public section

/-! A real step of exponentially small size and exact reciprocal.
Eventual agreement at segment endpoints suffices. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.TrialSegment
open Implicit Spectrum
variable {κ : Type} {l : Filter κ} {Z s : κ → ℂ} {a b : ℝ} {f g w f' g' w' : κ → ℂ}
  {hz : Tendsto (Complex.re ∘ Z) l atTop}

def shortStep (Z : κ → ℂ) (a : ℝ) (x : κ) : ℂ := Real.exp (-a*(Z x).re)

lemma shortStep_rate (hz : Tendsto (Complex.re ∘ Z) l atTop) (a : ℝ) :
    Rate l (Complex.re ∘ Z) a (shortStep Z a) := by
  intro r hr
  filter_upwards [hz.eventually_ge_atTop 0] with x hx
  rw [shortStep,Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hr.le) hx)

lemma shortStep_cancel (Z : κ → ℂ) (a : ℝ) : shortStep Z (-a)*shortStep Z a = 1 := by
  ext x
  simp only [shortStep,Pi.mul_apply,Pi.one_apply,← Complex.ofReal_mul,← Real.exp_add,neg_neg,neg_mul,
    add_neg_cancel,Real.exp_zero,Complex.ofReal_one]

theorem secant_rebase (h : (valueGrade hz).Secant a b s f g w)
    (hf : f =ᶠ[l] f') (hg : g =ᶠ[l] g') (hw : w =ᶠ[l] w') :
    (valueGrade hz).Secant a b s f' g' w' := by
  refine ⟨Rate.congr h.base hf,Rate.congr h.slope hg,Rate.congr h.error ?_⟩
  filter_upwards [hf,hg,hw] with x hf hg hw
  simp only [Pi.sub_apply,Pi.mul_apply,hf,hg,hw]

theorem secant_pivot (h : (valueGrade hz).Secant a b s f g w)
    (hb : b ≤ 0) (hg : (valueGrade hz).holds 0 g) :
    (valueGrade hz).Secant (a+b) 0 s 0 g (w-f) := by
  refine ⟨(valueGrade hz).zero _,hg,?_⟩
  rw [sub_zero]
  exact (valueGrade hz).weaken h.error (by linarith)

end Hilbert16.Flags.TrialSegment

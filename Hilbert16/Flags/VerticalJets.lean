module

public import Hilbert16.Flags.VerticalTaylor

@[expose] public section

/-! Each derivative of a vertical Taylor term costs at most
one power of the imaginary coordinate. -/

noncomputable section
open Function Set Filter Topology Complex Asymptotics
namespace Hilbert16.Flags.Vertical
open TrialSegment CauchyGreen
variable {β : Type} {m : Filter β} {f : β → ℝ → ℂ} {z : β → ℂ}

structure Recedes (f : β → ℝ → ℂ) (z : β → ℂ) (m : Filter β) : Prop where
  real : ∀ᶠ x in m,AnalyticAt ℝ (f x) (z x).re
  coeff : ∀ k,Tendsto (fun x => iteratedDeriv k (f x) (z x).re) m (𝓝 0)
  height : Tendsto (fun x => (z x).im) m (𝓝 0)

variable (h : Recedes f z m)
include h

lemma Recedes.piece (N j k r : ℕ) (c : ℂ) (hr : r = 0 ∨ N+r ≤ j) :
    (fun x => ‖iteratedFDeriv ℝ N (term (f x) c j k) (z x)‖) =o[m] (fun x => |(z x).im|^r) := by
  induction N generalizing j k with
  | zero =>
    have hh := (((h.coeff k).const_mul c).norm).div_const (j.factorial:ℝ)
    simp only [mul_zero,norm_zero,zero_div] at hh
    refine isLittleO_iff.mpr fun ε he => ?_
    filter_upwards [hh.eventually_le_const he,h.height.abs.eventually_le_const (by simp : |(0:ℝ)| < 1)] with x hx hu
    rw [norm_norm,norm_iteratedFDeriv_zero,term,norm_smul,divided,norm_div,norm_pow,
      Real.norm_eq_abs,Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ j.factorial),Real.norm_of_nonneg (by positivity)]
    have hw := pow_le_pow_of_le_one (abs_nonneg _) hu (show r ≤ j by omega)
    rw [div_mul_eq_mul_div,mul_div_assoc,mul_comm]
    exact mul_le_mul hx hw (by positivity) he.le
  | succ N ih =>
    let a := column reCLM
    let b := column imCLM
    have hp := ih j (k+1) (by omega)
    have hq := ih (j-1) k (by omega)
    have ht := (hp.const_mul_left ‖a‖).add (hq.const_mul_left ‖b‖)
    refine isLittleO_iff.mpr fun ε he => ?_
    filter_upwards [h.real,ht.bound he] with x hx hu
    let g := term (f x) c j (k+1)
    let t := term (f x) c (j-1) k
    have hg : ContDiffAt ℝ N g (z x) := (smooth _ _ _ _ _ hx).contDiffAt
    have ht : ContDiffAt ℝ N t (z x) := (smooth _ _ _ _ _ hx).contDiffAt
    have ha := a.norm_iteratedFDeriv_comp_left hg le_rfl
    have hb := b.norm_iteratedFDeriv_comp_left ht le_rfl
    have hv : fderiv ℝ (term (f x) c j k) =ᶠ[𝓝 (z x)]
        (if j = 0 then a ∘ g else a ∘ g + b ∘ t) := by
      filter_upwards [continuous_re.continuousAt.eventually hx.eventually_analyticAt] with w hw
      rw [derivative _ _ _ _ _ hw]
      split
      · rw [add_zero];rfl
      rfl
    change ‖‖a‖ * ‖iteratedFDeriv ℝ N g (z x)‖ + ‖b‖*‖iteratedFDeriv ℝ N t (z x)‖‖ ≤ _ at hu
    rw [Real.norm_of_nonneg (by positivity)] at hu
    rw [norm_norm,← norm_iteratedFDeriv_fderiv,(hv.iteratedFDeriv ℝ N).eq_of_nhds]
    apply le_trans _ hu
    split
    · exact ha.trans (le_add_of_nonneg_right (by positivity))
    rw [iteratedFDeriv_add_apply (a.contDiff.contDiffAt.comp _ hg) (b.contDiff.contDiffAt.comp _ ht)]
    exact (norm_add_le _ _).trans (add_le_add ha hb)

lemma Recedes.jets (N k : ℕ) : Tendsto (fun x => ‖iteratedFDeriv ℝ N (field (f x) k) (z x)‖) m (𝓝 0) := by
  have hv (j : ℕ) : Tendsto (fun x => ‖iteratedFDeriv ℝ N (term (f x) (Complex.I^j) j j) (z x)‖) m (𝓝 0) :=
    (h.piece N j j 0 (Complex.I^j) (Or.inl rfl)).tendsto_zero_of_tendsto (by simp only [pow_zero];exact tendsto_const_nhds : Tendsto (fun x => |(z x).im|^0) m (𝓝 1))
  induction k with
  | zero => simpa [field] using hv 0
  | succ k ih =>
    have ht := ih.add (hv (k+1))
    rw [add_zero] at ht
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ht
    filter_upwards [h.real] with x hx
    rw [show field (f x) (k+1) = field (f x) k + term (f x) (Complex.I^(k+1)) (k+1) (k+1) from Finset.sum_range_succ _ _,
      iteratedFDeriv_add_apply (analytic _ _ _ hx).contDiffAt (smooth _ _ _ _ _ hx).contDiffAt]
    exact norm_add_le _ _

lemma Recedes.defects (N k r : ℕ) (hr : N+r ≤ k) :
    (fun x => ‖iteratedFDeriv ℝ N (dbar (field (f x) k)) (z x)‖) =o[m] (fun x => |(z x).im|^r) := by
  refine (h.piece N k (k+1) r (Complex.I^k/2) (Or.inr hr)).congr' ?_ .rfl
  filter_upwards [h.real] with x hx
  have ht : dbar (field (f x) k) =ᶠ[𝓝 (z x)] term (f x) (Complex.I^k/2) k (k+1) :=
    (continuous_re.continuousAt.eventually hx.eventually_analyticAt).mono fun w hw => defect _ _ _ hw
  rw [(ht.iteratedFDeriv ℝ N).eq_of_nhds]

end Hilbert16.Flags.Vertical





module

public import Hilbert16.Realization.Moving.Regular

@[expose] public section

/-! Control of a dependent logarithm beyond the side of its
own band. Its affine expression only involves smaller scales. -/

noncomputable section

namespace Hilbert16.Flags.Layout.TestPath

open Set Filter Topology Gluing

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  (D : L.TestPath a b A B U p drift) {i j : Fin (n+1)} {z : ℂ} {ε δ : ℝ}

open Complex

variable {r : Fin (n+1)} {Y : ℝ}

lemma sector_window (hz : z ∈ D.sector i) : z ∈ window B := by
  have h := (D.shape i).at_height hz.1
  have ht := (D.strip_mem hz).2
  exact ⟨by linarith [hz.1],ht.trans_lt ((div_lt_one (D.rate_pos _ hz.1)).mpr (by linarith [h.large]))⟩

lemma exp_deriv_le (D : L.TestPath a b A B U p) (hj : j ≤ i) (hz : z ∈ D.sector i) :
    ‖_root_.deriv (D.Z j) z‖ ≤ Real.exp (L.realPath a b i z.re+1) * (2*L.realPath a b i z.re^2) := by
  have hu := D.sector_mono hj hz
  have ha : L.realPath a b j z.re ≤ L.realPath a b i z.re := by
    rcases hj.eq_or_lt with rfl | hj
    · rfl
    exact sub_nonneg.mp ((D.gapRate hj).pos hz.1).le
  have hr := (abs_le.mp (D.strip j z hu).real_error).2
  have he := (D.hol hu).differentiableAt.hasDerivAt.cexp.deriv
  change _root_.deriv (D.Z j) z = _ at he
  rw [he,norm_mul,norm_exp]
  refine mul_le_mul (Real.exp_le_exp.mpr (by linarith)) ?_ (norm_nonneg _) (Real.exp_pos _).le
  have hs : L.rate a b j z.re ≤ L.rate a b i z.re := by
    rcases hj.eq_or_lt with rfl | hj
    · rfl
    exact (D.rate_lt hj hz.1).le
  exact (D.deriv j z (D.strip_mem hu)).trans
    (mul_le_mul_of_nonneg_left (hs.trans ((D.logRate _).upper_sq hz.1)) two_pos.le)

lemma dependent (hr : L.dep r) :
    L.path a b r = fun z => (∑ j, (L.coeff r j:ℂ) * D.Z j z) + b r z := by
  ext z
  rw [path_rule,rule,ite_eq_left hr]
  rfl

lemma dependent_hol (D : L.TestPath a b A B U p) (hr : L.dep r) (hj : L.child r ≤ i) (hz : z ∈ D.sector i)
    (hh : AnalyticAt ℂ (b r) z) : AnalyticAt ℂ (L.path a b r) z := by
  rw [D.dependent hr]
  refine (Finset.analyticAt_fun_sum _ fun j _ => ?_).add hh
  by_cases h : L.coeff r j = 0
  · simp only [h,ofReal_zero,zero_mul]; exact analyticAt_const
  exact analyticAt_const.mul (D.hol (D.sector_mono ((L.coeff_le_child h).trans hj) hz)).cexp

lemma dependent_rate (D : L.TestPath a b A B U p) (hr : L.dep r) (hj : L.child r ≤ i) (hz : z ∈ D.sector i)
    (hh : AnalyticAt ℂ (b r) z) (hY : ‖_root_.deriv (b r) z‖ ≤ Y) :
    ‖_root_.deriv (L.path a b r) z‖ ≤ ((∑ j, |L.coeff r j|) + |Y|) *
      (Real.exp (L.realPath a b i z.re+1) * (2*L.realPath a b i z.re^2)) := by
  let X := Real.exp (L.realPath a b i z.re+1) * (2*L.realPath a b i z.re^2)
  have hx : 1 ≤ X := by
    have hu := (D.rates i _ hz.1).large
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by linarith)) (by nlinarith)
  let g := fun j => (L.coeff r j:ℂ) * _root_.deriv (D.Z j) z
  have hd (j : Fin (n+1)) :
      HasDerivAt (fun z => (L.coeff r j:ℂ)*D.Z j z) (g j) z ∧ ‖g j‖ ≤ |L.coeff r j| * X := by
    by_cases h : L.coeff r j = 0
    · simp only [g,h,ofReal_zero,zero_mul,norm_zero,abs_zero,le_refl,and_true]
      exact hasDerivAt_const _ _
    have ht := (L.coeff_le_child h).trans hj
    have he : AnalyticAt ℂ (D.Z j) z := (D.hol (D.sector_mono ht hz)).cexp
    refine ⟨he.differentiableAt.hasDerivAt.const_mul _,?_⟩
    unfold g
    rw [norm_mul,norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (D.exp_deriv_le ht hz) (abs_nonneg _)
  have he := ((HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hd j).1).add hh.differentiableAt.hasDerivAt).deriv
  rw [D.dependent hr]
  change _root_.deriv (fun z => (∑ j, (L.coeff r j:ℂ)*D.Z j z) + b r z) z = _ at he
  rw [he,add_mul,Finset.sum_mul]
  exact (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (hd j).2))
    ((hY.trans (le_abs_self _)).trans (le_mul_of_one_le_right (abs_nonneg Y) hx)))

lemma cutoff_allowed (hr : L.dep r) (hj : L.child r ≤ i) (hi : i < r) (hz : z ∈ D.zone i) :
    D.Allowed i 1 z ‖D.Z r z‖ := by
  have hh : ‖D.Z r z‖ = L.cutoffWeight a b r none z := by simp [Z,cutoffWeight,Defects.Site.secondary,norm_exp]
  rw [hh]
  exact .cutoff i r none le_rfl (D.zone_sector _ hz) hr hi hj (by simp) ((D.motion i).buffer _ hz)
    (fun h => h.false.elim)

end Hilbert16.Flags.Layout.TestPath

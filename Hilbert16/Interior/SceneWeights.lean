module

public import Hilbert16.Interior.SceneRadius

@[expose] public section

/-! # Simultaneously balancing finitely many vanishing coefficients -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene

variable {α ι : Type} {U : Generic α} [Fintype ι] [Nonempty ι]
  (C : Clock U) (f : ι → ScalarAt α) (w : ι → ℕ)

structure Balance where
  scale : Scale C
  small : Tendsto scale.s U.line (𝓝 0)
  coeff : ι → ℂ
  limit : ∀ k, Tendsto (fun z => f k z / (scale.s z:ℂ)^(w k)) U.line (𝓝 (coeff k))
  active : ∃ k, coeff k ≠ 0

theorem balance (hw : ∀ k, 0 < w k) (hf : ∀ k, Expr U (f k))
    (ht : ∀ k, Tendsto (f k) U.line (𝓝 0)) :
    (∀ᶠ z in U.line, ∀ k, f k z = 0) ∨ Nonempty (Balance C f w) := by
  classical
  let q := fun k z => ‖f k z‖ ^ (w k : ℝ)⁻¹
  have hn (k z) : 0 ≤ q k z := Real.rpow_nonneg (norm_nonneg _) _
  have he (k z) : q k z ^ w k = ‖f k z‖ := Real.rpow_inv_natCast_pow (norm_nonneg _) (hw k).ne'
  obtain ⟨i,hi⟩ := eventually_max (F := U.line) q
  by_cases hp : ∀ᶠ z in U.line, 0 < q i z
  swap
  · left
    filter_upwards [hi,Ultrafilter.eventually_not.mpr hp] with z hi h k
    have hh := le_antisymm ((hi k).trans (le_of_not_gt h)) (hn k z)
    exact norm_eq_zero.mp (by rw [← he,hh,zero_pow (hw k).ne'])
  right
  have hq : RealExpr U (q i) := by
    simpa only [RealExpr,q,Base.power,Rat.cast_inv,Rat.cast_natCast] using (hf i).absPower (w i:ℚ)⁻¹
  have hq' : Tendsto (q i) U.line (𝓝 0) := by
    have ha := (ht i).norm
    rw [norm_zero] at ha
    exact ha.rpow_const_nhds_zero (inv_pos.mpr (by exact_mod_cast hw i))
  obtain ⟨S,v,hv,hs⟩ := Scale.prepare C hq hp
  let u := fun k z => f k z/(q i z:ℂ)^w k
  have hu (k) : ∃ l, Tendsto (u k) U.line (𝓝 l) := by
    refine bounded_limit (B := 1) ?_
    filter_upwards [hi,hp] with z hi hp
    simp only [u,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
      div_le_one (pow_pos hp _),← he]
    exact pow_le_pow_left₀ (hn k z) (hi k) _
  choose l hl using hu
  have hm : ‖l i‖ = 1 := by
    refine tendsto_nhds_unique (hl i).norm (tendsto_const_nhds.congr' ?_)
    filter_upwards [hp] with z hp
    simp only [u,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
      ← he,div_self (pow_ne_zero _ hp.ne')]
  refine ⟨⟨S,S.small hq' hv hs,fun k => l k*(v:ℂ)^w k,?_,
    i,mul_ne_zero (norm_ne_zero_iff.mp (by rw [hm]; exact one_ne_zero)) (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hv.ne'))⟩⟩
  intro k
  refine ((hl k).mul ((Complex.continuous_ofReal.continuousAt.tendsto.comp hs).pow (w k))).congr' ?_
  filter_upwards [hp] with z hp
  simp only [u,Function.comp_apply,Complex.ofReal_div,div_pow]
  exact div_mul_div_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hp.ne'))

end Hilbert16.Interior.Scene


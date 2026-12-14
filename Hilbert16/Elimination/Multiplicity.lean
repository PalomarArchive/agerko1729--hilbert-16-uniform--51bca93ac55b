module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Analytic.Polynomial

@[expose] public section

/-!
# The multiplicity drop in Lemma 8.8

After centering, the coefficient just below the leading one is zero.
After rescaling, some lower coefficient survives. These two facts
exclude a root of the original multiplicity at any new base point.
-/

noncomputable section
open Polynomial Set Filter Topology
namespace Hilbert16.Elimination

theorem multiplicity_drop (P : Polynomial ℝ) {m : ℕ} (hm : 0 < m)
    (hdeg : P.natDegree = m) (hcenter : P.coeff (m-1) = 0)
    (hlower : ∃ j < m, P.coeff j ≠ 0) (a : ℝ) : P.rootMultiplicity a < m := by
  have hp : P ≠ 0 := by rintro rfl; simp at hdeg; omega
  by_contra! h
  have he := eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le ((monic_X_sub_C a).pow m)
    ((le_rootMultiplicity_iff hp).mp h) (by simp [natDegree_pow,hdeg])
  have hn : P.nextCoeff = 0 := by
    rw [nextCoeff_of_natDegree_pos (by omega),hdeg,hcenter]
  have hc := congrArg Polynomial.nextCoeff he
  rw [hn,nextCoeff_C_mul,(monic_X_sub_C a).nextCoeff_pow,nextCoeff_X_sub_C,nsmul_eq_mul] at hc
  have h₁ : (m:ℝ) * (-a) = 0 :=
    (mul_eq_zero.mp hc.symm).resolve_left (leadingCoeff_ne_zero.mpr hp)
  have ha : a = 0 := neg_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left (Nat.cast_ne_zero.mpr hm.ne'))
  obtain ⟨j,hj,hnj⟩ := hlower
  have hj' := congrArg (fun q : Polynomial ℝ => q.coeff j) he
  simp only [ha,map_zero,sub_zero,coeff_C_mul,coeff_X_pow,ite_eq_right hj.ne,mul_zero] at hj'
  exact hnj hj'

theorem eval_order {P : Polynomial ℝ} (hp : P ≠ 0) (a : ℝ) :
    analyticOrderAt (fun x => P.eval x) a = (P.rootMultiplicity a : ℕ∞) := by
  obtain ⟨Q,he,hq⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hp a
  have ha (Q : Polynomial ℝ) : AnalyticAt ℝ (fun x => Q.eval x) a :=
    AnalyticOnNhd.eval_polynomial Q a (mem_univ _)
  refine (ha P).analyticOrderAt_eq_natCast.mpr
    ⟨fun x => Q.eval x,ha Q,fun h => hq (dvd_iff_isRoot.mpr h),Eventually.of_forall fun x => ?_⟩
  have hh := congrArg (Polynomial.eval x) he
  simpa only [eval_mul,eval_pow,eval_sub,eval_X,eval_C,smul_eq_mul] using hh

/-- The polynomial in the rescaled coordinate, allowing the coefficients
to incorporate the factorials and the powers of the inverse derivative. -/
def centered (m : ℕ) (g : ℝ) (c : ℕ → ℝ) : Polynomial ℝ :=
  monomial m g + ∑ j ∈ Finset.range (m-1), monomial j (c j)

theorem centered_coeff (m n : ℕ) (g : ℝ) (c : ℕ → ℝ) :
    (centered m g c).coeff n = (if n = m then g else 0) + if n < m-1 then c n else 0 := by
  simp [centered,coeff_monomial,eq_comm]

theorem centered_degree {m : ℕ} {g : ℝ} {c : ℕ → ℝ} (hg : g ≠ 0) :
    (centered m g c).natDegree = m := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
    simp [centered_coeff,ne_of_gt hi,show ¬ i < m-1 by omega]
  · simpa [centered_coeff,show ¬ m < m-1 by omega] using hg

theorem centered_order {m : ℕ} {g : ℝ} {c : ℕ → ℝ} (hg : g ≠ 0)
    (hc : ∃ i < m-1, c i ≠ 0) (a : ℝ) :
    analyticOrderAt (fun u => (centered m g c).eval u) a < (m : ℕ∞) := by
  obtain ⟨j,hj,hc⟩ := hc
  have hm : 0 < m := by omega
  have hd := centered_degree (m := m) (c := c) hg
  have hp : centered m g c ≠ 0 := by intro he; simp [he] at hd; omega
  rw [eval_order hp,ENat.natCast_lt_natCast]
  refine multiplicity_drop _ hm hd (by simp [centered_coeff, show m-1 ≠ m by omega]) ?_ _
  exact ⟨j,by omega,by simpa [centered_coeff,show j ≠ m by omega,hj] using hc⟩

end Hilbert16.Elimination

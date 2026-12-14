module

public import Hilbert16.Interior.LinkClusterInput

@[expose] public section

/-! # The cluster variables at real arguments and normalized time -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Interior.Links.Dual
open Transfer Transfer.Cluster
variable {I Q Y : Type} [Fintype I] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    {D : RealForm Q Y} {R : RealKey Q I → ℝ} {p : Q}
    (T : Taylor D R p) (P : Profile I) {A : ℝ} (hA : 0 < A)

def rates (a : I → ℝ) (s L t : ℝ) (i : I) :=
  a i * layer (P.left i) (rate (P.ω i) s) L t

open scoped Classical in
def drop (x : I → ℝ) (i : I) := if i ∈ P.live then 0 else x i

def values (a : I → ℝ) (z : ℝ) : Option I → ℂ
  | none => z
  | some i => a i

omit [Fintype I] in
theorem erased (a : I → ℝ) (z : ℝ) : Letters.erase (active P) (values a z) = values (drop P a) z := by
  classical
  funext i
  cases i with
  | none => simp [Letters.erase,active,values]
  | some i => by_cases h : i ∈ P.live <;> simp [Letters.erase,active,values,drop,h]

theorem carrier_real [FiniteDimensional ℝ Q] (y : RealKey Q I) (a : I → ℝ) (z : ℝ) (ha : AnalyticAt ℝ R (y.1,a,z)) :
    carrier D R ((form D I).toC y,values a z) = R (y.1,a,z) :=
  ((form D I).extended ha).2

theorem profile_value (e : Bool) (a : Charge) (d s L t : ℝ) :
    Complex.exp (-value (if e then shift d a else 0) (↑(s-d))*(L*t)) *
    Complex.exp (-value (if e then 0 else shift d a) (↑(s-d))*(L-L*t)) = layer e (rate a s) L t := by
  have hv (u) : value 0 u = 0 := by simp [value]
  cases e <;> simp only [Bool.false_eq_true,↓reduceIte,hv,value_shift,neg_zero,zero_mul,Complex.exp_zero,
    one_mul,mul_one] <;> simp only [layer,side,Bool.false_eq_true,↓reduceIte,Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_sub,Complex.ofReal_mul,
    Complex.ofReal_one] <;> congr 1 <;> ring

theorem state_real (y : RealKey Q I) (d s L t z : ℝ) :
    (input T P hA d).state ((↑(s-d),↑L),(form D I).toC y) (L*t) (↑(z/scale T)) =
      values (rates P y.2.1 s L t) z := by
  funext i
  cases i with
  | none =>
    have ht : (scale T:ℂ) ≠ 0 := by exact_mod_cast (scale_pos T).ne'
    simp [Input.state,input,Letters.profiles,Mode.letter,letters,degree,amplitudes,values,value,ht,
      mul_div_cancel₀]
  | some i =>
    simp only [Input.state,input,Letters.profiles,Mode.letter,letters,degree,amplitudes,values,rates,pow_zero,
      mul_one,mul_assoc,profile_value,Complex.ofReal_mul]
    rfl

theorem small_rates {s L t : ℝ} (hs : Margin P s A) (hL : 0 ≤ L) (ht : t ∈ Time) (a : I → ℝ) :
    ‖rates P a s L t‖ ≤ ‖a‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  rw [Real.norm_eq_abs,rates,abs_mul,abs_of_pos (layer_positive ..)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (layer_le_one _ (hs.sign i) hL ht)).trans (norm_le_pi_norm a i)

theorem small_drop (a : I → ℝ) : ‖drop P a‖ ≤ ‖a‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  unfold drop
  split
  · simpa only [norm_zero] using norm_nonneg a
  exact norm_le_pi_norm a i

end Hilbert16.Interior.Links.Dual

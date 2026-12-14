module

public import Hilbert16.Interior.AffineData

@[expose] public section

/-! # Corrected amplitudes for both lists in an additive annulus -/

namespace Hilbert16.Interior.Additive

open Dulac Set Filter Function
open scoped Topology

noncomputable section

structure ListData (n : ℕ) where
  left : Fin n → Bool
  r : Fin n → ℝ
  b : Fin n → ℝ

namespace ListData

variable {n : ℕ} (E : ListData n)

def quick (e : Profile n) (β : Amplitudes n) : ListData n := ⟨e.endAt,e.r,β⟩

def slow (e : Profile n) : ListData n := ⟨e.endAt,0,fun i => rate (e.endAt i) (e.r i)⟩

def val (a : Amplitudes n) (γ w : ℝ) (i : Fin n) :=
  a i*monomial (rate (E.left i) (4*E.r i)) (E.b i) γ w

def coeff (a : Amplitudes n) (v : Params) (i : Fin n) :=
  a i*normalize (E.left i) (E.r i) (E.b i) v

def field (a : Amplitudes n) (v : Params) (w : ℝ) (i : Fin n) :=
  a i*fast (E.left i) (E.r i) (E.b i) v w

theorem identity {w : ℝ × Plane} (h : Positive w) (a : Amplitudes n) {t : ℝ} (ht : 0 < t) :
    E.field (E.coeff a (affine w)) (affine w) t = E.val a w.1 t := by
  funext i
  rw [field,coeff,mul_assoc,h.corner.normalize_eq _ _ _ ht,h.delta_eq]
  rfl

theorem analytic_coeff {v : Params} (h : Corner v) (a : Amplitudes n) :
    AnalyticAt ℝ (fun w : Amplitudes n × Params => E.coeff w.1 w.2) (a,v) :=
  analyticAt_pi_iff.mpr fun i => (analyticAt_pi_iff.mp analyticAt_fst i).mul
    ((h.analytic_normalize _ _ _).comp_of_eq analyticAt_snd rfl)

def cap (δ : ℝ) := δ/Real.exp ‖E.b‖

theorem positive {δ : ℝ} (hd : 0 < δ) : 0 < E.cap δ := div_pos hd (Real.exp_pos _)

theorem bound {w : ℝ × Plane} (h : Positive w) {a : Amplitudes n} {δ : ℝ} (hd : 0 < δ)
    (hx : ‖E.val a w.1 w.2.1‖ < E.cap δ) (hy : ‖E.val a w.1 w.2.2‖ < E.cap δ) :
    ‖E.coeff a (affine w)‖ < δ := by
  refine (pi_norm_lt_iff hd).mpr fun i => ?_
  let e := E.left i
  let t := peak e w.2
  have hc : |E.val a w.1 t i| < E.cap δ := by
    unfold t peak
    split
    · exact (norm_le_pi_norm _ i).trans_lt hx
    exact (norm_le_pi_norm _ i).trans_lt hy
  have he := h.corner.normalize_bound e (E.r i) (E.b i)
  rw [h.delta_eq,h.endpoint] at he
  change _ ≤ Real.exp |E.b i| * monomial _ _ _ t at he
  have hp : 0 < normalize (E.left i) (E.r i) (E.b i) (affine w) := Real.exp_pos _
  have hp' : 0 < monomial (rate (E.left i) (4*E.r i)) (E.b i) w.1 t := Real.exp_pos _
  calc
    _ ≤ |E.val a w.1 t i| * Real.exp |E.b i| := by
      simp only [Real.norm_eq_abs,coeff,val,abs_mul,abs_of_pos hp,abs_of_pos hp']
      convert mul_le_mul_of_nonneg_left he (abs_nonneg (a i)) using 1
      unfold e
      ring
    _ ≤ |E.val a w.1 t i| * Real.exp ‖E.b‖ :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (norm_le_pi_norm E.b i)) (abs_nonneg _)
    _ < δ := (lt_div_iff₀ (Real.exp_pos _)).mp hc

end ListData
end
end Hilbert16.Interior.Additive

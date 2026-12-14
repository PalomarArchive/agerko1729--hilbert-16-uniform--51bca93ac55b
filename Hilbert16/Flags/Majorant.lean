module

public import Hilbert16.Flags.Germ
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Data.List.OfFn

@[expose] public section

/-!
# A uniform summable majorant for the monomial Taylor coefficients

The ordinary center varies throughout a single smaller ball, the
same ball for all degrees. A loss depending on the finite number
of arguments pays for the ordered coordinate words.
-/

noncomputable section
open Set Function
open scoped NNReal ENNReal
namespace Hilbert16.Flags.Generated
variable {K E : Type*} [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E]

theorem origin_majorant (p : FormalMultilinearSeries K E K)
    {r s : ℝ≥0} (h : (r:ℝ≥0∞) + s < p.radius) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : E), ‖x‖₊ ≤ r → ∀ k, ‖p.changeOrigin x k‖ * (s:ℝ)^k ≤ C := by
  let A (k : ℕ) (t : ℝ≥0) :=
    ∑' j : Σ l : ℕ, {v : Finset (Fin (k+l)) // v.card = l}, ‖p (k+j.1)‖₊ * t^j.1
  have hs : Summable (fun k => A k r * s^k) := by
    simpa only [A,← NNReal.tsum_mul_right] using
      (NNReal.summable_sigma.mp (p.changeOriginSeries_summable_aux₁ h)).2
  let C := ∑' k, A k r * s^k
  refine ⟨C,C.coe_nonneg,fun x hx k => ?_⟩
  have hr : (r : ℝ≥0∞) < p.radius := (le_add_right le_rfl).trans_lt h
  have hx' := (ENNReal.coe_le_coe.mpr hx).trans_lt hr
  have hle : A k ‖x‖₊ ≤ A k r := by
    exact Summable.tsum_le_tsum (fun j => by gcongr)
      (p.changeOriginSeries_summable_aux₂ hx' k) (p.changeOriginSeries_summable_aux₂ hr k)
  have hb : ‖p.changeOrigin x k‖₊ * s^k ≤ C :=
    (mul_le_mul_of_nonneg_right ((p.nnnorm_changeOrigin_le k hx').trans hle)
      zero_le).trans (hs.le_tsum k (fun _ _ => zero_le))
  exact_mod_cast hb

abbrev Tuple (I : Type*) := Σ k : ℕ, Fin k → I

variable {I : Type*} [Fintype I]

def factor (I : Type*) [Fintype I] : ℝ := (Fintype.card I : ℝ) + 1

theorem factor_pos : 0 < factor I := by unfold factor; positivity

theorem tuple_majorant (C : ℝ) (hC : 0 ≤ C) :
    Summable (fun u : Tuple I => C / factor I ^ u.1) := by
  classical
  have hp := factor_pos (I := I)
  apply (summable_sigma_of_nonneg (fun _ => div_nonneg hC (pow_nonneg hp.le _))).mpr
  refine ⟨fun _ => (hasSum_fintype _).summable,?_⟩
  have hlt : (Fintype.card I : ℝ) / factor I < 1 :=
    (div_lt_one hp).mpr (lt_add_one _)
  have H := (summable_geometric_of_lt_one (by positivity) hlt).mul_left C
  convert H using 1
  ext k
  simp only [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow,div_pow]
  ring

theorem word_majorant (C : ℝ) (hC : 0 ≤ C) :
    Summable (fun w : List I => C / factor I ^ w.length) :=
  (List.equivSigmaTuple.summable_iff).mpr (tuple_majorant C hC)

end Hilbert16.Flags.Generated

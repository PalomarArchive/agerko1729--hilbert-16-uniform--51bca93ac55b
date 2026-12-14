module

public import Hilbert16.Flags.VerticalTube

@[expose] public section

/-! Recovering a complex target with exact real coherence
to the chosen order. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Gaussian

structure Adjusted (n : ℕ) extends Data (n+2) where
  height : ℝ
  target : ℂ

namespace Adjusted
variable {n : ℕ} (P : Adjusted n)

def change := weights (n+1) (P.height,P.target - P.toData.path 0 (point P.center P.height))
def line (k : ℕ) := P.toData.path k + amend k (n+1) P.center P.change

theorem analytic (k : ℕ) (z : ℂ) : AnalyticAt ℂ (P.line k) z :=
  (P.toData.analytic k z).add (amend_analytic _ _ _ _ _)

theorem symmetric (k : ℕ) (z : ℂ) : P.line k (conj z) = conj (P.line k z) := by
  simp only [line,Pi.add_apply,Data.symmetric,amend_symmetric,map_add]

theorem deriv (k : ℕ) (z : ℂ) : HasDerivAt (P.line k) (P.line (k+1) z) z :=
  (P.toData.deriv k z).add (amend_deriv _ _ _ _ _)

theorem complexJet (k : ℕ) : iteratedDeriv k (P.line 0) = P.line k := by
  induction k with
  | zero => simp
  | succ k ih => rw [iteratedDeriv_succ,ih];exact funext fun z => (P.deriv k z).deriv

theorem realJet (k : ℕ) :
    iteratedDeriv k (fun x : ℝ => (P.line 0 x).re) = fun x : ℝ => (P.line k x).re := by
  induction k with
  | zero => simp
  | succ k ih => rw [iteratedDeriv_succ,ih];exact funext fun z => (P.deriv k z).real_of_complex.deriv

theorem matched (k : ℕ) (hk : k ≤ n) : P.line k P.center = P.toData.path k P.center := by
  rw [line,Pi.add_apply,amend_zero (Nat.lt_succ_of_le hk),add_zero]

theorem anchor : P.line 0 P.center = ↑(P.limit+P.offset) :=
  (P.matched _ (Nat.zero_le _)).trans P.toData.anchor

theorem prescribed (hc : P.jetRate ≠ 0) (k : Fin n) :
    P.line (k.val+1) P.center = P.jets (k.castAdd 2) :=
  (P.matched _ k.isLt).trans (P.toData.prescribed hc (k.castAdd 2))

theorem returns (k : ℕ) (hd : 0 < P.valueRate) (hc : 0 < P.jetRate) :
    Tendsto (fun u : ℝ => P.line k u) atTop (𝓝 (P.toData.base k)) := by
  simpa only [line,Pi.add_apply,add_zero] using
    (P.toData.returns k hd hc).add (amend_returns k (n+1) P.center P.change)

def precise (C : ℝ) := ‖P.target-P.toData.taylor P.height‖ ≤ C*|P.height|^(n+3)

theorem hits {C : ℝ} (h : P.precise C) : P.line 0 (point P.center P.height) = P.target := by
  by_cases hv : P.height = 0
  · have ht := h
    rw [precise,hv,abs_zero,zero_pow (by omega),mul_zero,norm_le_zero_iff,sub_eq_zero,Data.taylor,
      TrialSegment.poly_zero] at ht
    rw [ht,hv]
    simpa [point,Data.vertical] using P.matched 0 (Nat.zero_le _)
  rw [line,Pi.add_apply,change,amend_value _ _ hv]
  exact add_sub_cancel _ _

lemma change_zero (h : P.height = 0) : P.change = 0 := by
  simp [change,weights,h,axis,kernel]

theorem change_bound (n : ℕ) : ∃ M ≥ 0,∀ (P : Adjusted n) (C : ℝ),P.precise C →
    1 ≤ P.jetRate → P.valueRate ∈ Icc 0 P.jetRate → P.jetRate * |P.height| ≤ 1 →
    ‖P.change‖ ≤ (C + (|P.offset| * P.valueRate^(n+3) + P.toData.cost * P.jetRate^(n+3)) * M)*|P.height| := by
  obtain ⟨M,hM,hm⟩ := Data.taylor_bound (n+2) 1
  refine ⟨M,hM,fun P C ht hc hd hv => ?_⟩
  by_cases hz : P.height = 0
  · rw [P.change_zero hz,norm_zero,hz,abs_zero,mul_zero]
  let v := P.height
  let A := C + (|P.offset| * P.valueRate^(n+3) + P.toData.cost * P.jetRate^(n+3)) * M
  have hb := hm P.toData v hc hd hv
  have he : ‖P.target - P.toData.path 0 (point P.center v)‖ ≤ A * |v|^(1+(n+1+1)) := by
    rw [show 1+(n+1+1)=n+3 by omega,show A=_+_ from rfl,add_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (P.toData.taylor v) _).trans (add_le_add ht ?_)
    rwa [norm_sub_rev]
  have h₁ := (le_mul_of_one_le_left (abs_nonneg P.height) hc).trans hv
  simpa only [pow_one,change,v,A] using weights_error (n+1) 1 hz h₁ he

end Adjusted
end Hilbert16.Flags.Gaussian

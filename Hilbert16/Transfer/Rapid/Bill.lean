module

public import Hilbert16.Transfer.Rapid.Profile

@[expose] public section

/-! Polynomial losses from the angular margin can be
paid for by the slow exponential. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type*}
open scoped Classical
namespace Rapid
variable {L : Letters I} {ω : ℝ} {j i m n : ℕ}
open Residue
variable {δ B : ℝ} {N : ℕ} {u : Charge}
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {J : Set Y} {F : Family L J} {y : Y} {C d A T : ℝ} {w : List I}
namespace Scheme
variable (P : Scheme F ω)
include P

def bill (_P : Scheme F ω) (i : ℕ) := 2048*(steps ω i 1:ℝ)*base ω i/ω
lemma bill_pos (i : ℕ) : 0 ≤ P.bill i := by
  have := P.pos
  have h : 0 ≤ base ω i := by linarith [base_lower (i := i) P.pos,Nat.cast_nonneg (α := ℝ) i]
  unfold bill; positivity

lemma expense {v : ℝ} (hv : 0 < v) (hs : v ≤ 2) (hb : P.bill i ≤ v*z.re) :
    rate ω (v/128) i ≤ Real.exp (ω*z.re/16) := by
  have h := base_one P.pos (by linarith : 0 < v/128) (by linarith) i
  unfold rate
  refine (pow_le_pow_left₀ (zero_le_one.trans h) (show base ω i/(v/128) ≤ Real.exp (base ω i/(v/128)) by
    linarith [Real.add_one_le_exp (base ω i/(v/128))]) _).trans ?_
  rw [← Real.exp_nat_mul,Real.exp_le_exp,← mul_div_assoc,div_le_iff₀ (by linarith)]
  rw [bill,div_le_iff₀ P.pos] at hb
  linarith only [hb]

theorem paid {R : Grid} {v : ℝ} {t : ℂ} (hc : R.Margin c v) (hb : P.bill i ≤ v*z.re)
    (hz : 1 < z.re) (hw : 32 ≤ ω*z.re) (hu : ‖z‖ ≤ Real.exp (ω*z.re/16))
    (hd : ‖t-c‖ ≤ 2*Grid.width v c) : P.Reserve (v/128) i t⁻¹ z := by
  have hi := P.expense hc.pos hc.short hb
  refine ⟨disk hc hd,hz.trans_le ((le_abs_self _).trans (Complex.abs_re_le_norm _)),?_,hi,?_⟩
  · rw [neg_mul,neg_div,Real.exp_neg,one_div,inv_lt_inv₀ (Real.exp_pos _) two_pos]
    linarith [Real.add_one_le_exp (ω*z.re/2)]
  have hv : 3 ≤ Real.exp (ω*z.re/16) := by linarith [Real.add_one_le_exp (ω*z.re/16)]
  rw [norm_amp]
  have h₀ := rate_one P.pos (by linarith [hc.pos] : 0 < v/128) (by linarith [hc.short]) i
  calc
    _ ≤ Real.exp (ω*z.re/16)*Real.exp (ω*z.re/16)*(Real.exp (ω*z.re/16)^2*Real.exp (-ω*z.re)) := by gcongr
    _ ≤ _ := by rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]; linarith

end Scheme
end Rapid
end Hilbert16.Transfer.Cluster


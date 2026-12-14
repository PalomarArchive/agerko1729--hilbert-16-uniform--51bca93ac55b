module

public import Hilbert16.Transfer.Annulus.Point

@[expose] public section

/-! Summable bounds for a retained term and the derivative
contributions it generates. -/

noncomputable section
namespace Hilbert16.Transfer.Sector.Annulus
open Set Filter Topology Function
variable {I Y : Type} {q Q z w : ℂ} {M b r s t x : ℝ} {σ : Bool}

namespace Site
variable (A : Site I) (p : Path I) (u : Act I) (o : Bool) (i : I)
open scoped Classical
variable {k n : ℕ} {κ ε μ : ℝ}

variable (B : Budget A.L ε μ)
namespace Point
variable {A B} (h : A.Point B κ w z) {l r : ℕ}
include h

lemma drive (hs : Saving (A.L.pitch i) k l r) :
    ‖A.drive i w z‖*Real.exp (A.save w l r+(A.L.pitch i).high) ≤
      Real.exp (extra A.G k*A.size)*ε*B.V i := by
  let d := (A.L.cost i:ℝ)
  have hx := h.toRange.pure (A.letter i k) hs
  have hp : ((A.L.pitch i).high:ℝ) ≤ d := by
    apply Nat.cast_le.mpr; unfold Law.cost Grid.size; omega
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hh : Real.exp (4*d)*Real.exp ((A.L.pitch i).high:ℝ) ≤ Real.exp (μ*d) := by
    rw [← Real.exp_add,Real.exp_le_exp]; nlinarith [h.rich,A.L.loss_pos]
  rw [Site.drive,norm_mul,norm_mul,norm_pow,Real.exp_add]
  calc
    _ ≤ ‖A.g i‖ * (‖A.tone (A.L.pitch i) w‖ * Real.exp (A.save w l r)) * Real.exp ((A.L.pitch i).high:ℝ) := by
      have hw := pow_le_one₀ (n:=A.L.order i) (norm_nonneg _) h.state
      linarith only [mul_le_mul_of_nonneg_left hw (show 0 ≤ ‖A.g i‖*‖A.tone (A.L.pitch i) w‖ *
        Real.exp (A.save w l r)*Real.exp ((A.L.pitch i).high:ℝ) by positivity)]
    _ ≤ ‖A.g i‖*Real.exp (4*d+extra A.G k*A.size)*Real.exp ((A.L.pitch i).high:ℝ) := by gcongr
    _ ≤ Real.exp (extra A.G k*A.size)*(‖A.g i‖*Real.exp (μ*d)) := by
      rw [Real.exp_add]
      linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ ‖A.g i‖ *Real.exp (extra A.G k*A.size) by positivity)]
    _ ≤ _ := by rw [mul_assoc (Real.exp _)]; exact mul_le_mul_of_nonneg_left (h.ready.add i) (Real.exp_pos _).le

lemma force : ‖A.drive i w z‖ ≤ B.V i := by
  have hv := h.drive i (Saving.zero _ 0)
  simp only [save,extra,Nat.cast_zero,zero_mul,mul_zero,zero_add,Real.exp_zero,one_mul] at hv
  exact ((le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (Nat.cast_nonneg _))).trans hv).trans
    (mul_le_of_le_one_left (B.nonneg i) B.small)

lemma rhs : ‖A.RHS w z‖ ≤ 1/8 :=
  ((B.sums.of_norm_bounded h.force).hasSum.norm_le_of_bounded B.sums.hasSum h.force).trans B.bound

lemma unit (n : ℕ) : ‖z^n‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) h.state

def big (A : Site I) (p : Path I) (w : ℂ) (n : ℕ) := A.L.length p*‖A.core p w‖*‖A.log w‖^n

lemma term_le : A.L.length p*‖A.term p w z‖ ≤ big A p w (logs p) := by
  rw [term,norm_mul,value,norm_mul,norm_pow,big,← mul_assoc,← mul_assoc]
  have := A.L.length_one p
  exact mul_le_of_le_one_right (by positivity) (h.unit _)

lemma sharp_le : ‖A.sharp p w z‖ ≤ big A p w (logs p) := by
  rw [sharp,norm_mul,norm_mul,Complex.norm_natCast]
  refine (mul_le_of_le_one_right (by positivity) (h.unit _)).trans ?_
  have ht : (A.L.degree p:ℝ) ≤ A.L.length p := by unfold Law.length; exact_mod_cast (A.L.size p).2.1
  rw [value,norm_mul,norm_pow,big,mul_comm _ (A.L.degree p:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_right ht (by positivity)

lemma bend_le : ‖A.bend p w z‖ ≤ 4*big A p w (logs p) := by
  have hh := (A.L.size p).1
  let c := A.L.level p
  have he : |A.G.speed c| ≤ A.L.length p := by
    rw [Grid.speed,abs_mul,abs_of_pos A.G.pos]
    refine (mul_le_of_le_one_left (abs_nonneg _) A.G.small).trans ?_
    have hc : (c.count:ℝ) ≤ A.L.extent p := Nat.cast_le.mpr (show c.count ≤ A.L.extent p from by unfold c; omega)
    unfold Law.length; linarith [c.balance,Nat.cast_nonneg (α:=ℝ) c.common]
  have ht : ‖A.δ*A.q/w‖ ≤ 4 := by
    rw [norm_div,norm_mul,div_le_iff₀ (zero_lt_one.trans_le h.toRange.wlarge)]
    exact (mul_le_of_le_one_left (norm_nonneg _) h.small).trans h.left
  rw [bend,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have hx := mul_le_mul he ht (norm_nonneg _) (zero_le_one.trans (A.L.length_one p))
  unfold c at hx
  linarith only [mul_le_mul_of_nonneg_right hx (norm_nonneg (A.term p w z)),h.term_le p]

lemma lower_le : ‖A.lower p w z‖ ≤ big A p w (logs p-1) := by
  have hl := A.L.length_one p
  unfold lower; split_ifs
  · rw [norm_mul,norm_div,norm_mul,norm_mul,Complex.norm_natCast,norm_pow]
    refine (mul_le_of_le_one_right (by positivity) (h.unit _)).trans ((div_le_self (by positivity) h.toRange.wlarge).trans ?_)
    unfold big
    rw [mul_comm (‖A.core p w‖) (logs p:ℝ)]
    gcongr
    exact (Nat.cast_le.mpr (A.L.counts p).2).trans (le_add_of_nonneg_left zero_le_one)
  rw [norm_zero,big]; positivity

end Point
end Site
end Hilbert16.Transfer.Sector.Annulus

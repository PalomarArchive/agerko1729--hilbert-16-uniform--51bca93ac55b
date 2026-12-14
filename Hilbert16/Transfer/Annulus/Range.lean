module

public import Hilbert16.Transfer.Annulus.Site

@[expose] public section

/-! Bounds retaining any fixed number of opposite fast factors
for the terminal remainder. -/

noncomputable section
namespace Hilbert16.Transfer.Sector.Annulus
open Set Filter Topology Function
variable {I Y : Type} {q Q z w : ℂ} {M b r s t x : ℝ} {σ : Bool}

namespace Site
variable (A : Site I) (p : Path I) (u : Act I) (o : Bool) (i : I)
open scoped Classical
variable {k n : ℕ} {κ ε μ : ℝ}


def size := 100*(1+Real.log ‖A.Q‖)
def dist (w : ℂ) (left : Bool) := if left then (A.clock w-A.q).re else (A.Q-A.clock w).re
def step (w : ℂ) (left : Bool) := Real.log ‖w‖-Real.log ‖if left then A.q else A.Q‖
def save (w : ℂ) (l r : ℕ) := A.G.s*(l*A.dist w true+r*A.dist w false)

structure Range (A : Site I) (w : ℂ) : Prop where
  side : w ∈ A.P.region
  inner : 8 < ‖A.q‖
  outer : 2 < ‖A.Q‖
  left : ‖A.q‖ ≤ 4*‖w‖
  right : ‖w‖ ≤ 4*‖A.Q‖
  sign : ∀ l,0 ≤ A.dist w l
  damp : ∀ l,A.G.K*|A.step w l| ≤ A.dist w l+A.G.K
  log : ‖A.log w‖ ≤ A.size
  small : ‖A.δ‖ ≤ 1

lemma tone_norm (c : Charge) (w : ℂ) :
    ‖A.tone c w‖=Real.exp (A.G.s*(c.high*A.step w false-c.low*A.step w true+
      A.G.first c*A.step w true+A.G.last c*A.step w false) -
      A.save w c.left c.right + ((c.up:ℝ)-c.down)*Real.log ‖w‖) := by
  simp only [tone,factor,seed,phase,norm_mul,norm_div,power_norm,Complex.norm_exp,Grid.exponent,
    Complex.mul_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,Complex.neg_re,Complex.neg_im,
    Complex.natCast_re,Complex.natCast_im,neg_zero,zero_mul,sub_zero,← Real.exp_sub,← Real.exp_add,
    save,step,dist,Bool.false_eq_true,↓reduceIte]
  congr 1
  ring

lemma first_bound (c : Charge) (h : c.a ≤ 2*A.G.K*c.left) :
    |(A.G.first c:ℝ)| ≤ A.G.K*c.left := by
  have he : (c.a:ℝ) ≤ 2*A.G.K*c.left := by exact_mod_cast h
  rw [Grid.first,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,Int.cast_natCast,abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) c.a]

lemma last_bound (c : Charge) (h : c.b ≤ 2*A.G.K*c.right) :
    |(A.G.last c:ℝ)| ≤ A.G.K*c.right := A.first_bound {left:=c.right,a:=c.b} h

namespace Range
variable {A} (h : A.Range w)
include h

lemma wlarge : 1 ≤ ‖w‖ := by linarith [h.inner,h.left]
lemma qne : A.q ≠ 0 := norm_pos_iff.mp (by linarith [h.inner])
lemma wide : 1 ≤ A.size := by unfold size; linarith [Real.log_nonneg (show 1 ≤ ‖A.Q‖ by linarith [h.outer])]
lemma upper : Real.log ‖w‖ ≤ 4+Real.log ‖A.Q‖ := by
  have he := Real.log_le_log (zero_lt_one.trans_le h.wlarge) h.right
  rw [Real.log_mul (by norm_num) (by linarith [h.outer])] at he
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
lemma down : -4 ≤ A.step w true := by
  have he := Real.log_le_log (norm_pos_iff.mpr h.qne) h.left
  rw [Real.log_mul (by norm_num) (by linarith [h.wlarge])] at he
  change -4 ≤ Real.log ‖w‖-Real.log ‖A.q‖
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
lemma up : A.step w false ≤ 4 := by change Real.log ‖w‖-Real.log ‖A.Q‖ ≤ 4; linarith [h.upper]
lemma extent (l : Bool) : |A.step w l| ≤ A.size := by
  have ha := Real.log_nonneg h.wlarge
  have hb := Real.log_nonneg (show 1 ≤ ‖A.q‖ by linarith [h.inner])
  have hc := Real.log_nonneg (show 1 ≤ ‖A.Q‖ by linarith [h.outer])
  have he := h.down
  cases l <;> simp only [step,size,Bool.false_eq_true,↓reduceIte,abs_le] at he ⊢ <;> constructor <;> linarith [h.upper]
lemma raised (hn : (n:ℝ) ≤ 2*‖A.Q‖) : A.step w false + Real.log (max 1 (n/‖w‖)) ≤ 4 := by
  rcases le_total (n/‖w‖) 1 with hu|hu
  · rw [max_eq_left hu,Real.log_one,add_zero]; exact h.up
  have hw := zero_lt_one.trans_le h.wlarge
  have hr : 0 < (n:ℝ) := by rw [le_div_iff₀ hw] at hu; linarith
  have he := Real.log_le_log hr hn
  rw [Real.log_mul (by norm_num) (by linarith [h.outer])] at he
  simp only [max_eq_right hu,Real.log_div hr.ne' hw.ne',step,Bool.false_eq_true,↓reduceIte]
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

lemma credit (l : Bool) (a : ℝ) {j : ℕ} (hj : j ≤ n) (ha : |a| ≤ A.G.K*(n:ℝ)) :
    a*A.step w l - n*A.dist w l + j*A.dist w l ≤ A.G.K*(n+A.size*j) := by
  have ht : 0 ≤ (n:ℝ)-j := sub_nonneg.mpr (Nat.cast_le.mpr hj)
  have hr : a*A.step w l ≤ (A.G.K*n:ℝ)*|A.step w l| := (le_abs_self (a*A.step w l)).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right ha (abs_nonneg _))
  have hu := mul_le_mul_of_nonneg_left (h.damp l) ht
  have hv := mul_le_mul_of_nonneg_left (h.extent l) (show 0 ≤ (A.G.K:ℝ)*j by positivity)
  linarith only [hr,hu,hv,show 0 ≤ (A.G.K:ℝ)*j by positivity]

end Range
end Site
end Hilbert16.Transfer.Sector.Annulus

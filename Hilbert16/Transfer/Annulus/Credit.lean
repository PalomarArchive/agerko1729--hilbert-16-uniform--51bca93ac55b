module

public import Hilbert16.Transfer.Annulus.Range

@[expose] public section

/-! Charge savings for a homogeneous function and its logarithms.
The ordinary polynomial loss depends only on the saved charge. -/

noncomputable section
namespace Hilbert16.Transfer.Sector.Annulus
open Set Filter Topology Function
variable {I Y : Type} {q Q z w : ℂ} {M b r s t x : ℝ} {σ : Bool}

namespace Site
variable (A : Site I) (p : Path I) (u : Act I) (o : Bool) (i : I)
open scoped Classical
variable {k n : ℕ} {κ ε μ : ℝ}


def extra (G : Grid) (k : ℕ) := (2*(G.K:ℝ)+2)*k
lemma extra_nonneg (G : Grid) (k : ℕ) : 0 ≤ extra G k := by unfold extra; positivity

structure Part (A : Site I) (c : Charge) (k d : ℕ) : Prop where
  first : c.a ≤ 2*A.G.K*c.left
  last : c.b ≤ 2*A.G.K*c.right
  up : c.up ≤ k
  size : A.G.size c+c.count ≤ d

lemma part (k : ℕ) (hk : (A.L.level p).common ≤ k) :
    A.Part (A.L.level p) k (A.L.extent p) := by
  have h := A.L.bounds p
  exact ⟨h.1,h.2.1,h.2.2.2.1.trans hk,(A.L.size p).1⟩

lemma letter (k : ℕ) : A.Part (A.L.pitch i) k (A.L.cost i) := by
  refine ⟨A.L.first i,A.L.last i,by rw [A.L.noUp]; exact Nat.zero_le _,?_⟩
  unfold Law.cost G
  omega

structure Saving (c : Charge) (k l r : ℕ) : Prop where
  left : l ≤ c.left
  right : r ≤ c.right
  low : l ≤ k
  high : r ≤ k
lemma Saving.zero (c : Charge) (k : ℕ) : Saving c k 0 0 := by constructor <;> omega

namespace Range
variable {A} (h : A.Range w) {l r d : ℕ} {c : Charge}
include h

lemma tone (hp : A.Part c k d) (hs : Saving c k l r) (hu : A.step w false + t ≤ 4) :
    ‖A.tone c w‖ * Real.exp (A.G.s*c.high*t)*Real.exp (A.save w l r) ≤
      Real.exp (4*d + (2*A.G.K+1)*k*A.size) := by
  have hv := h.credit true _ hs.left (A.first_bound c hp.first)
  have hw := h.credit false _ hs.right (A.last_bound c hp.last)
  have h₁ := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) c.high)
  have h₂ := mul_le_mul_of_nonneg_left h.down (Nat.cast_nonneg (α:=ℝ) c.low)
  have hd : (c.high:ℝ)+c.low+A.G.K*(c.left+(c.right:ℝ)) ≤ d := by
    have := hp.size
    unfold Grid.size Charge.count at this
    exact_mod_cast (show c.high+c.low+A.G.K*(c.left+c.right) ≤ d by omega)
  have hf := h.wide
  have hg : (l:ℝ)+r ≤ 2*k := by exact_mod_cast (show l+r ≤ 2*k by have := hs.low; have := hs.high; omega)
  have hj : (c.high:ℝ)*(A.step w false+t) - c.low*A.step w true +
      A.G.first c*A.step w true+A.G.last c*A.step w false+
      ((l:ℝ)-c.left)*A.dist w true+((r:ℝ)-c.right)*A.dist w false
      ≤ 4*d+2*A.G.K*k*A.size := by
    have hh := mul_le_mul_of_nonneg_left hg (show 0 ≤ A.G.K*A.size by positivity)
    linarith only [hv,hw,h₁,h₂,hd,hh,show 0 ≤ A.G.K*(c.left+(c.right:ℝ)) by positivity]
  have he := (mul_le_mul_of_nonneg_left hj A.G.pos.le).trans (mul_le_of_le_one_left (by positivity) A.G.small)
  have hi : ((c.up:ℝ)-c.down)*Real.log ‖w‖ ≤ k*A.size := by
    have hle : Real.log ‖w‖ ≤ A.size := by unfold size; linarith [h.upper,Real.log_nonneg (show 1 ≤ ‖A.Q‖ by linarith [h.outer])]
    exact mul_le_mul ((sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr hp.up)) hle (Real.log_nonneg h.wlarge) (Nat.cast_nonneg _)
  rw [tone_norm,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  unfold save
  linarith only [he,hi]

lemma weighted (hp : A.Part c k d) (hs : Saving c k l r) (hu : (c.high:ℝ) ≤ 2*‖A.Q‖) (hn : n ≤ k) :
    ‖A.tone c w‖ * growth A.G.s c.high w * ‖A.log w‖^n * Real.exp (A.save w l r) ≤
      Real.exp (4*d+extra A.G k*A.size) := by
  have hv : ‖A.log w‖^n ≤ Real.exp ((k:ℝ)*A.size) := by
    rw [Real.exp_nat_mul]
    refine (pow_le_pow_left₀ (norm_nonneg _) h.log _).trans ((pow_le_pow_right₀ h.wide hn).trans ?_)
    exact pow_le_pow_left₀ (zero_le_one.trans h.wide) (by linarith [Real.add_one_le_exp A.size]) _
  rw [mul_right_comm,show 4*(d:ℝ)+extra A.G k*A.size = (4*d+(2*A.G.K+1)*k*A.size) + k*A.size by unfold extra; ring,
    Real.exp_add]
  exact mul_le_mul (h.tone hp hs (h.raised hu)) hv (by positivity) (by positivity)

lemma pure (hp : A.Part c k d) (hs : Saving c k l r) :
    ‖A.tone c w‖ * Real.exp (A.save w l r) ≤ Real.exp (4*d + extra A.G k*A.size) := by
  have hh := h.tone (t:=0) hp hs (by simpa using h.up)
  simp only [mul_zero,Real.exp_zero,mul_one] at hh
  have := h.wide
  refine hh.trans ?_
  unfold extra
  gcongr; norm_num

end Range
end Site
end Hilbert16.Transfer.Sector.Annulus

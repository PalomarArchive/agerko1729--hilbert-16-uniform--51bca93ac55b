module

public import Hilbert16.Transfer.Root.Segment

@[expose] public section

/-! The rate correction is integrated once along the variable
of the analytic profile. Its logarithmic part has positive
slow charge. -/

noncomputable section
namespace Hilbert16.Transfer.Sector.Root
open Set Filter Topology Function
variable {I Y : Type} {q Q z w : ℂ} {M b r s t x : ℝ} {σ : Bool}

open Law
namespace Site
variable (A : Site I) (p : Twig I) {v : Twig I} {i : I}
variable {C ε μ κ : ℝ} (B : Budget A.L ε μ)
open scoped Classical


def driftLaw (A : Site I) (v : I × Twig I) := A.L.resonance A.side A.b v.1 v.2
def shapeAt (A : Site I) (v : I × Twig I) := A.L.shape (A.L.level (.force v.1 v.2))
def intLaw (A : Site I) (v : I × Twig I) := (A.driftLaw v).int (A.shapeAt v).exp
def resLaw (A : Site I) (v : I × Twig I) := (A.driftLaw v).residue (A.shapeAt v).exp

def extra (s : ℝ) := Real.exp 2 * (margin s+400)
lemma extra_pos (h : 0 < s) : 0 < extra s := by have := margin_pos h; unfold extra; positivity
def factor (A : Site I) (v : I × Twig I) := amount (.force v.1 v.2)*(A.L.extent (.force v.1 v.2)+1)*extra A.L.s

lemma int_guard (v : I × Twig I) : A.L.Guard A.side A.b (A.L.level (.force v.1 v.2)) (A.intLaw v) (A.factor v) := by
  have h := A.L.resonance_guard A.side A.b v.1 v.2
  let p := Twig.force v.1 v.2
  refine (h.integrate (A.L.space _) (by norm_num) rfl).enlarge ?_
  have hi : (A.L.shape (A.L.level p)).high ≤ A.L.extent p :=
    (mul_le_of_le_one_left (Nat.cast_nonneg _) A.L.small).trans (Nat.cast_le.mpr (A.index_le p))
  have hp := amount_pos p
  have hx := margin_pos A.L.pos
  unfold factor extra Profile.factor
  rw [mul_assoc (amount p),mul_left_comm ((A.L.extent p:ℝ)+1)]
  gcongr
  nlinarith [Nat.cast_nonneg (α:=ℝ) (A.L.extent p)]

lemma res_guard (v : I × Twig I) : A.L.Guard A.side A.b (A.L.level (.force v.1 v.2)) (A.resLaw v) (A.factor v) := by
  have h := A.L.resonance_guard A.side A.b v.1 v.2
  let p := Twig.force v.1 v.2
  refine (h.residue (A.L.space _) (by norm_num) rfl).enlarge ?_
  have hp := amount_pos p
  have hx := margin_pos A.L.pos
  unfold factor extra
  rw [mul_assoc (amount p),mul_left_comm ((A.L.extent p:ℝ)+1)]
  refine mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (Real.exp_pos _).le ?_) hp.le
  apply one_le_mul_of_one_le_of_one_le <;> linarith [Nat.cast_nonneg (α:=ℝ) (A.L.extent p)]

lemma positive_res (v : I × Twig I) (h : A.N (.force v.1 v.2) = 0) :
    (A.driftLaw v).res (A.shapeAt v).exp = 0 := by
  have ht := A.L.active v.1
  have hh : (A.L.level (.force v.1 v.2)).2 ≠ 0 := by
    simp only [N,level,Prod.fst_add,Prod.snd_add] at h ⊢
    omega
  have hu : (A.shapeAt v).exp < 0 := by
    change A.L.s*A.N (.force v.1 v.2) - A.L.s*(A.L.level (.force v.1 v.2)).2 + 0 < 0
    rw [h,Nat.cast_zero,mul_zero,zero_sub,add_zero]
    exact neg_neg_of_pos (mul_pos A.L.pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hh)))
  simp [Kernel.res,stop,hu]

def integral (A : Site I) (v : I × Twig I) (w : ℂ) := A.u (.force v.1 v.2)*(A.intLaw v).funOf w
def residue (A : Site I) (v : I × Twig I) := A.u (.force v.1 v.2)*(A.driftLaw v).res (A.shapeAt v).exp
def log (w : ℂ) := Complex.log w - Complex.log A.q
def primitive (A : Site I) (v : I × Twig I) (w : ℂ) := A.integral v w + A.residue v * A.log w
def S (κ : ℝ) (w : ℂ) := ∑' v : I × Twig I, cut κ (A.N (.force v.1 v.2)) (A.primitive v w)

lemma primitive_ode (v : I × Twig I) (hw : w ∈ A.P.region) :
    HasDerivAt (A.primitive v) (A.rate v.1 v.2 w / w) w := by
  have ht := (A.L.resonance_guard A.side A.b v.1 v.2).int_deriv hw
  have hq := (Complex.hasDerivAt_log (A.P.slit hw)).sub_const (Complex.log A.q)
  refine ((ht.const_mul (A.u (.force v.1 v.2))).add (hq.const_mul (A.residue v))).congr_deriv ?_
  unfold residue shapeAt driftLaw rate
  ring

namespace Point
variable {A B} (h : A.Point B κ C w z) (v : I × Twig I)
include h

lemma primitive_mask {K : Kernel} (hK : A.L.Guard A.side A.b (A.L.level (.force v.1 v.2)) K (A.factor v)) :
    Mask κ (A.N (.force v.1 v.2)) (A.u (.force v.1 v.2)*K.funOf w) (extra A.L.s*A.capRate B v) := by
  let p := Twig.force v.1 v.2
  have hp := extra_pos A.L.pos
  refine ⟨mul_nonneg hp.le (A.cap_pos _ B),fun hn => ?_⟩
  refine (h.toRange.envelope p hK (hn.le.trans h.last)).trans ?_
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
  have hu := mul_le_mul_of_nonneg_left (h.toPaid.value p) hp.le
  unfold factor capRate
  unfold p at hu ⊢
  convert hu using 1; ring

lemma integral_mask :
    Mask κ (A.N (.force v.1 v.2)) (A.integral v w) (extra A.L.s*A.capRate B v) :=
  h.primitive_mask v (A.int_guard v)

lemma residue_mask :
    Mask κ (A.N (.force v.1 v.2)) (A.residue v) (extra A.L.s*A.capRate B v) :=
  h.primitive_mask v (A.res_guard v)

lemma primitive_bound (hl : ‖A.log w‖ ≤ r) :
    ‖cut κ (A.N (.force v.1 v.2)) (A.primitive v w)‖ ≤ extra A.L.s*(1+r)*A.capRate B v := by
  unfold cut primitive
  rw [mul_add,← mul_assoc]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul _ (A.log w)]
  exact (add_le_add (h.integral_mask v).small
    (mul_le_mul (h.residue_mask v).small hl (norm_nonneg _) (h.residue_mask v).pos)).trans_eq (by ring)

end Point
end Site
end Hilbert16.Transfer.Sector.Root


module

public import Hilbert16.Transfer.Annulus.Primitive
public import Hilbert16.Transfer.Annulus.Budget

@[expose] public section

/-! Evaluation of profiles at physical position and corrected
action. The left and right exponential charges retain their
individual multiplicities. -/

noncomputable section
namespace Hilbert16.Transfer.Sector.Annulus
open Set Filter Topology Function
variable {I Y : Type} {q Q z w : ℂ} {M b r s t x : ℝ} {σ : Bool}


structure Site (I : Type) where
  L : Law I
  q : ℂ
  Q : ℂ
  δ : ℂ
  g : I → ℂ
  σ : Bool

namespace Site
variable (A : Site I) (p : Path I) (u : Act I) (o : Bool) (i : I)
open scoped Classical

abbrev G := A.L.G
abbrev P := A.G.region A.σ
def log := Grid.log A.q
def clock (w : ℂ) := w + A.δ*A.q*A.log w
def phase (c : Charge) (w : ℂ) :=
  Complex.exp (-A.G.s*(c.left*(A.clock w-A.q)+c.right*(A.Q-A.clock w)))
def seed (c : Charge) := power (A.G.s*((c.low:ℝ)-A.G.first c)) A.q /
  power (A.G.s*(c.high+(A.G.last c:ℝ))) A.Q
def factor (c : Charge) (w : ℂ) := A.seed c*A.phase c w
def tone (c : Charge) (w : ℂ) := A.factor c w*power (A.G.shape c).exp w
def drive (i : I) (w z : ℂ) := A.g i*A.tone (A.L.pitch i) w*z^A.L.order i
def RHS (w z : ℂ) := ∑' i,A.drive i w z

lemma phase_add (c d : Charge) (w : ℂ) : A.phase (c.plus d) w=A.phase c w*A.phase d w := by
  simp only [phase,Charge.plus,Nat.cast_add,← Complex.exp_add]
  congr 1
  ring

lemma seed_add (c d : Charge) : A.seed (c.plus d)=A.seed c*A.seed d := by
  simp only [seed,div_mul_div_comm,← power_add,Grid.first,Grid.last,Charge.plus,Nat.cast_add,
    Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  congr 2 <;> ring

lemma factor_add (c d : Charge) (w : ℂ) : A.factor (c.plus d) w=A.factor c w*A.factor d w := by
  rw [factor,phase_add,seed_add,factor,factor]; ring

lemma tone_add (c d : Charge) (w : ℂ) : A.tone (c.plus d) w=A.tone c w*A.tone d w := by
  rw [tone,← (A.G.merge c d).exp_eq,power_add,factor_add,tone,tone]; ring

@[simp] lemma factor_none (w : ℂ) : A.factor {} w=1 := by simp [factor,phase,seed,Grid.first,Grid.last]
@[simp] lemma tone_none (w : ℂ) : A.tone {} w=1 := by simp [tone,Grid.exponent,Grid.first,Grid.last]
lemma tone_up (c : Charge) (hc : c.up=0) (hw : w ≠ 0) :
    A.tone {c with up:=1} w=A.tone c w*w := by
  have he : (A.G.shape {c with up:=1}).exp=(A.G.shape c).exp+1 := by
    simp only [Grid.exponent,Grid.first,Grid.last,hc,Nat.cast_zero,Nat.cast_one]; ring
  unfold tone
  rw [he,power_add,power_one hw,mul_assoc]
  rfl

lemma tone_lower (hw : w ≠ 0) : A.tone {down:=1} w=1/w := by
  have he : (A.G.shape {down:=1}).exp=0-1 := by simp [Grid.exponent,Grid.first,Grid.last]
  rw [tone,he,power_sub,power_zero,power_one hw,show A.factor {down:=1} w=A.factor {} w from rfl,factor_none,one_mul]

lemma tone_bend (hq : A.q ≠ 0) (hw : w ≠ 0) : A.tone {low:=A.G.D} w=A.q/w := by
  have he : (A.G.shape {low:=A.G.D}).exp=0-1 := by simp [Grid.exponent,Grid.first,Grid.last,A.G.unit]
  rw [tone,he,power_sub,power_zero,power_one hw]
  simp [factor,seed,phase,Grid.first,Grid.last,A.G.unit,power_one hq,div_eq_mul_inv]

lemma factor_deriv (c : Charge) (hw : w ∈ A.P.region) :
    HasDerivAt (A.factor c) (A.G.speed c*(1+A.δ*A.q/w)*A.factor c w) w := by
  have hl : HasDerivAt A.log w⁻¹ w := (Complex.hasDerivAt_log (A.P.slit hw)).sub_const _
  have hd : HasDerivAt A.clock (1+A.δ*A.q/w) w := by
    exact ((hasDerivAt_id' w).add (hl.const_mul _)).congr_deriv (by rw [div_eq_mul_inv])
  have hs := (((hd.sub_const A.q).const_mul (c.left:ℂ)).add ((hd.const_sub A.Q).const_mul (c.right:ℂ))).const_mul (-(A.G.s:ℂ))
  refine (hs.cexp.const_mul _).congr_deriv ?_
  unfold factor phase Grid.speed
  simp only [Pi.add_apply]
  push_cast
  ring

end Site
end Hilbert16.Transfer.Sector.Annulus

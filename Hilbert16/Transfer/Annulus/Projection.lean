module

public import Hilbert16.Transfer.Annulus.Slots

@[expose] public section

/-! Factoring signed slow powers at the two endpoints. -/

noncomputable section
namespace Hilbert16.Transfer.Sector.Annulus
open Set Filter Topology Function
variable {I Y : Type} {q Q z w : ℂ} {M b r s t x : ℝ} {σ : Bool}

namespace Site
variable (A : Site I) (p : Path I) (u : Act I) (o : Bool) (i : I)
open scoped Classical
open Root.Scene (ratio ratio_ne power_mul_nat)
variable (c : Charge) (out : Bool)

lemma powers (hw : w ≠ 0) :
    A.seed c * power (A.G.shape c).exp w =
      ratio A.G.s A.q A.Q^(c.low+c.a) * ratio A.G.s w A.Q^(c.high+A.G.K*c.count) /
        (ratio A.G.s A.q A.Q^(A.G.K*c.left) * ratio A.G.s w A.Q^(c.low+c.a+c.b)) *
        (w^c.up/w^c.down) := by
  let x := A.G.s
  let K := A.G.K
  have hl : x*((c.low:ℝ)-A.G.first c)=x*(c.low+c.a:ℕ)-x*(K*c.left:ℕ) := by
    simp only [Grid.first,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Nat.cast_add,Nat.cast_mul,K]; ring
  have hr : x*((c.high:ℝ)+A.G.last c)=x*(c.high+K*c.right:ℕ)-x*c.b := by
    simp only [Grid.last,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Nat.cast_add,Nat.cast_mul,K]; ring
  have hv : (A.G.shape c).exp = x*(c.high+K*c.count:ℕ)-x*(c.low+c.a+c.b:ℕ)+c.up-c.down := by
    rw [Grid.exponent]
    simp only [x,K,Grid.first,Grid.last,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Charge.count,Nat.cast_add,Nat.cast_mul]
    ring
  unfold seed
  unfold x K at hl hr hv
  rw [hl,hr,hv]
  simp only [power_sub,power_add,power_nat _ hw,power_mul_nat,ratio,div_pow,Charge.count,mul_add,pow_add]
  field_simp [power_nz]

lemma split (hw : w ≠ 0) (ho : out=false → w=A.q) (hb : c.b ≤ 2*A.G.K*c.right) :
    A.seed c*power (A.G.shape c).exp w =
      (Root.Scene.coord out A.G.s A.q A.Q)^c.high *
      Scene.wave A.G c out (ratio A.G.s A.q A.Q) (if out then ratio A.G.s w A.Q else 1) /
      (ratio A.G.s A.q A.Q)^(A.G.K*edge c out) * (w^c.up/w^c.down) := by
  rw [A.powers c hw]
  congr 1
  cases out
  · rw [ho rfl]
    simp only [Scene.wave,edge,Root.Scene.coord,Bool.false_eq_true,↓reduceIte]
    have he := ratio_ne A.G.s A.q A.Q
    rw [pow_sub₀ _ he hb,show 2*A.G.K*c.right=A.G.K*c.right+A.G.K*c.right by ring]
    simp only [Charge.count,mul_add,pow_add]
    field_simp
  simp only [Scene.wave,edge,Root.Scene.coord,↓reduceIte,one_pow,one_mul,inv_pow]
  ring

end Site
end Hilbert16.Transfer.Sector.Annulus

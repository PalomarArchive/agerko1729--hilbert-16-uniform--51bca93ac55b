module

public import Hilbert16.Transfer.Annulus.Joint

@[expose] public section

/-! Cancellation between a primitive pair and the
term that generates it. -/

noncomputable section
namespace Hilbert16.Transfer.Sector.Annulus
open Set Filter Topology Function
variable {I Y : Type} {q Q z w : ℂ} {M b r s t x : ℝ} {σ : Bool}

namespace Site
variable (A : Site I) (p : Path I) (u : Act I) (o : Bool) (i : I)
open scoped Classical

def weight (w : ℂ) := A.base p u w*(A.src p u).funOf w/Grid.divisor (A.c p u) w * A.log w^(j p u)

lemma weight_eq (w : ℂ) : A.weight p u w =
    consume A.g A.δ u*A.L.mult p u*A.core p w*A.log w^(j p u)*
      (A.tone (A.L.gain (A.L.level p) u) w / Grid.divisor (A.c p u) w) := by
  simp only [weight,base,c,Law.next,tag_cons,factor_add,src,Law.source,Kernel.scale,Kernel.times,
    Grid.mon,Kernel.mon,Pi.mul_apply,core,tone]
  ring

lemma tone_gain (h : A.L.legal p u) (hq : A.q ≠ 0) (hw : w ≠ 0) :
    A.tone (A.L.gain (A.L.level p) u) w / Grid.divisor (A.c p u) w =
      match u with
      | .add i => A.tone (A.L.pitch i) w
      | .bend => A.q/w
      | .lower => 1/w := by
  cases u with
  | add i =>
    simp only [Grid.divisor,c,Law.balance_add,Law.gain]
    split_ifs
    · rw [A.tone_up _ (A.L.noUp i) hw,mul_div_cancel_right₀ _ hw]
    rw [div_one]
  | bend =>
    have hh : ¬ (A.c p .bend).balanced := mt (A.L.balance_bend p).mp h
    rw [Grid.divisor,ite_eq_right hh,div_one,Law.gain,A.tone_bend hq hw]
  | lower =>
    simp only [Grid.divisor,c,Law.balance_lower,Law.balanced,Law.gain]
    split_ifs
    · rw [A.tone_none]
    rw [div_one,A.tone_lower hw]

lemma cancellation (h : A.L.legal p u) (hq : A.q ≠ 0) (hw : w ≠ 0) :
    A.weight p u w*z^A.n p u = -A.incoming p u w z := by
  rw [weight_eq,A.tone_gain p u h hq hw]
  cases u with
  | add i =>
    simp only [consume,Law.mult,n,Law.degree,pow_add,incoming,sharp,value,drive,j,logBase,Complex.ofReal_neg,Complex.ofReal_natCast]
    ring
  | bend =>
    simp only [consume,Law.mult,n,Law.degree,incoming,bend,term,value,j,logBase,Complex.ofReal_neg]
    ring
  | lower =>
    simp only [consume,Law.mult,n,Law.degree,incoming,lower,j,logBase,Complex.ofReal_neg,Complex.ofReal_natCast,ite_eq_left h.1]
    ring

lemma joint_deriv (hw : w ∈ A.P.region) :
    HasDerivAt (A.joint p u) (A.weight p u w +
      A.G.speed (A.c p u)*(A.δ*A.q/w)*A.joint p u w +
      A.base p u w*A.G.leftOver (A.c p u) (A.src p u) (j p u) A.σ A.q w) w := by
  have ht := A.L.source_guard p u (A.L.parameter_guard p A.σ)
  have hd := A.G.derivative (q:=A.q) (A.c p u) (A.src p u) (j p u) ht hw
  have hb := (A.factor_deriv (A.c p u) hw).const_mul (A.tag ((u,false)::p))
  rw [A.joint_eq p u w,funext (A.joint_eq p u)]
  refine (hb.mul hd).congr_deriv ?_
  unfold weight base log
  ring

def variation (p : Path I) (w z b : ℂ) := A.sharp p w z*b + A.bend p w z + A.lower p w z

lemma mix_variation (w z b : ℂ) :
    A.mix p u (fun l => A.variation l w z b) = A.mix p u (fun l => A.sharp l w z)*b +
      A.mix p u (fun l => A.bend l w z) + A.mix p u (fun l => A.lower l w z) := by
  unfold mix variation; split_ifs <;> ring

theorem derivative (h : A.L.legal p u) (hq : A.q ≠ 0) {W Z : ℝ → ℂ} {a b : ℂ} {t : ℝ}
    (ht : W t ∈ A.P.region) (hw : HasDerivAt W a t) (hz : HasDerivAt Z (a*b) t) :
    HasDerivAt (fun t => A.mix p u (fun l => A.term l (W t) (Z t)))
      (a*(A.mix p u (fun l => A.variation l (W t) (Z t) b)-A.incoming p u (W t) (Z t))) t := by
  simp_rw [mix_term]
  rw [mix_variation,mix_sharp,mix_bend,mix_lower]
  have he := A.cancellation p u (z:=Z t) h hq (A.P.nz ht)
  refine (((A.joint_deriv p u ht).comp_of_eq t hw rfl).mul (hz.pow _)).congr_deriv ?_
  simp only [comp_apply,Pi.pow_apply]
  linear_combination a*he

end Site
end Hilbert16.Transfer.Sector.Annulus

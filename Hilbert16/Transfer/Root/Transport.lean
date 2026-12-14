module

public import Hilbert16.Transfer.Root.Point

@[expose] public section

/-! The scalar transport identity for an individual
iteration, including the resonant degree. -/

noncomputable section
namespace Hilbert16.Transfer.Sector.Root
open Set Filter Topology Function
variable {I Y : Type} {q Q z w : ℂ} {M b r s t x : ℝ} {σ : Bool}

open Law
namespace Site
variable (A : Site I) (p : Twig I) {v : Twig I} {i : I}


lemma coeff_deriv (hq : A.q ≠ 0) (hw : w ∈ A.P.region) :
    HasDerivAt (A.coeff p) (A.drift p w / w - A.L.speed (A.L.degree p)*A.coeff p w) w := by
  have h := A.L.parameter_guard A.side A.b
  cases p with
  | seed =>
    rw [show A.coeff .seed=fun _ => 1 from funext (A.coeff_seed)]
    simp [drift,speed,degree]
    exact hasDerivAt_const _ _
  | alter p =>
    have hf := (A.L.active_guard (0,A.L.D)).times (h p) (A.L.merge _ _)
    have hd := ode_release (L:=A.L) (n:=A.L.degree p) hf (-A.L.speed (A.L.degree p)) hw
    refine (hd.const_mul (A.u (.alter p))).congr_deriv ?_
    change A.u _*((if _ then 0 else _)-_*(A.L.parameter A.side A.b (.alter p)).funOf w) = _
    by_cases hn : A.L.degree p=1
    · simp [drift,speed,degree,hn]
    simp only [ite_eq_right hn,Kernel.times,Pi.mul_apply,A.L.negative (A.P.nz hw),Complex.ofReal_neg,drift,degree,coeff,A.u_alter _ hq]
    ring
  | force i p =>
    have hf := ((A.L.active_guard (A.L.pitch i)).times (h p) (A.L.merge _ _)).divide
    have hd := ode_release (L:=A.L) (n:=A.L.degree (.force i p)) hf (-(A.L.degree p:ℝ)) hw
    refine (hd.const_mul (A.u (.force i p))).congr_deriv ?_
    change A.u _*((if _ then 0 else _)-_*(A.L.parameter A.side A.b (.force i p)).funOf w) = _
    rw [drift,A.rate_eq]
    by_cases hn : A.L.degree (.force i p)=1
    · simp [rank,hn,speed]
    simp only [ite_eq_right hn,Kernel.shift,Kernel.times,Pi.mul_apply,Complex.ofReal_neg,Complex.ofReal_natCast,
      rank,Complex.ofReal_zero,coeff,A.u_force,part]
    ring
  | branch i p v =>
    have hf := (((A.L.active_guard (A.L.pitch i)).times (h p) (A.L.merge _ _)).times (h v) (A.L.merge _ _)).divide
    have hd := ode_release (L:=A.L) (n:=A.L.degree v) hf (A.L.rank i p) hw
    refine (hd.const_mul (A.u (.branch i p v))).congr_deriv ?_
    change A.u _*((if _ then 0 else _)-_*(A.L.parameter A.side A.b (.branch i p v)).funOf w) = _
    by_cases hn : A.L.degree v=1
    · simp [drift,degree,hn,speed]
    simp only [drift,degree,ite_eq_right hn,Kernel.shift,Kernel.times,Pi.mul_apply,rate_eq,coeff,A.u_branch,part]
    ring

def clock (w : ℂ) := A.L.slope*(w + A.δ*A.q)
def kick (p : Twig I) (w z : ℂ) := A.drift p w*z^A.L.degree p
def delta (p : Twig I) (w z : ℂ) := A.L.speed (A.L.degree p)*(A.δ*A.q)*A.term p w z

lemma kick_force (i : I) (w z : ℂ) : A.kick (.force i p) w z =
    -(A.force i w z * A.sharp p w z) + A.rate i p w*z := by
  have hh : A.rate i p w*z^A.L.degree (.force i p)=A.rate i p w*z := by
    by_cases h : A.L.degree (.force i p)=1
    · rw [h,pow_one]
    simp [rate_eq,rank,h]
  rw [kick,drift,add_mul,hh,degree,pow_add,force,sharp]
  ring

lemma kick_branch (i : I) (v : Twig I) (w z : ℂ) : A.kick (.branch i p v) w z =
    A.rate i p w * (if A.L.degree v=1 then 0 else A.term v w z) := by
  simp only [kick,drift,degree,term]
  split_ifs <;> ring

lemma kick_alter (w z : ℂ) : A.kick (.alter p) w z = -A.delta p w z := by
  simp only [kick,drift,delta,term,degree]; ring

lemma term_deriv (hq : A.q ≠ 0) {W Z : ℝ → ℂ} {u f : ℂ} (hw : W t ∈ A.P.region)
    (hW : HasDerivAt W (u*W t) t) (hZ : HasDerivAt Z (u*(A.clock (W t)*Z t+f)) t) :
    HasDerivAt (fun t => A.term p (W t) (Z t))
      (u*(A.clock (W t)*A.term p (W t) (Z t)+A.kick p (W t) (Z t)+A.sharp p (W t) (Z t)*f+A.delta p (W t) (Z t))) t := by
  refine (((A.coeff_deriv p hq hw).comp t hW).mul (hZ.pow _)).congr_deriv ?_
  simp only [comp_apply,Pi.pow_apply,term,clock,kick,sharp,delta,speed,Complex.ofReal_mul,Complex.ofReal_sub,
    Complex.ofReal_natCast,Complex.ofReal_one]
  rw [show (A.drift p (W t) / W t - _)*(u*W t)= u*(A.drift p (W t) -
      ((A.L.slope:ℂ)*(A.L.degree p-1)*A.coeff p (W t))*W t) by
    rw [mul_left_comm,sub_mul,div_mul_cancel₀ _ (A.P.nz hw)]]
  cases A.L.degree p with
  | zero => simp only [Nat.cast_zero,pow_zero]; ring
  | succ j => rw [Nat.add_sub_cancel,pow_succ]; ring

end Site
end Hilbert16.Transfer.Sector.Root


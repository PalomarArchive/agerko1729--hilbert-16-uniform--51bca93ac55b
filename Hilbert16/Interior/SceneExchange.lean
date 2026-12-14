module

public import Hilbert16.Interior.SceneSheet

@[expose] public section

/-! # Exchanging the two clocks on a nonstationary annulus -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Dulac Diagonal

variable {d : ℕ} {U : Generic (RegularField d)} {t z : Reading d}

theorem transverse.swap {x : Point (RegularField d)} (h : transverse t z x)
    {v : Plane} (hv : speed t x v ≠ 0) : transverse z t x := by
  obtain ⟨w,ht,hz⟩ := h
  refine ⟨speed z x w • v - speed z x v • w,?_,?_⟩
  · unfold speed
    rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm,sub_self]
  unfold speed at *
  rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,ht,mul_zero,sub_zero]
  exact mul_ne_zero hz hv

theorem joint_swap {Q : Type} {n : ℕ} (r β : Fin n → ℚ) (a : Space Q n) (t v : ℝ) :
    joint β r a v t = joint r β a t v := by simp only [joint,add_comm]

namespace Sheet
variable (A : Sheet U)

theorem reverse_price (x : Point (RegularField d)) :
    (A.B x.1)⁻¹*Real.exp (((-A.k:ℚ):ℝ)*A.v x+((-A.l:ℚ):ℝ)*A.t x) = (A.price x)⁻¹ := by
  simp only [Rat.cast_neg,neg_mul,← neg_add_rev,Real.exp_neg,price,mul_inv_rev,mul_comm]

theorem exchange : ∃ b, LocalFrame U A.v A.t b := by
  obtain ⟨e,he⟩ := A.sign
  refine ⟨Damping.flip e A.dir,A.frame.state,A.frame.clock,A.frame.vertical,?_,?_⟩
  · filter_upwards [he,A.frame.inc,A.slope A.dir] with x h hi hs
    rw [Damping.flipped,hs,← mul_assoc]
    exact mul_pos h hi
  exact (A.frame.cross.and A.frame.inc).mono fun x h => h.1.swap h.2.ne'

def swap : Sheet U where
  t := A.v
  v := A.t
  dir := A.exchange.choose
  frame := A.exchange.choose_spec
  smooth := A.smooth.mono fun _ h => h.symm
  Q := A.Q
  n := A.n
  point := A.point
  a := A.a
  r := A.β
  β := A.r
  powers i := (A.powers i).symm
  limit := A.limit.congr' (.of_forall fun _ => (joint_swap ..).symm)
  f w := (A.f w)⁻¹
  analytic := A.analytic.inv A.active
  active := inv_ne_zero A.active
  B x := (A.B x)⁻¹
  positive := A.positive.mono fun _ h => inv_pos.mpr h
  l := -A.k
  k := -A.l
  tracked := A.tracked.inv.congr (.of_forall fun x => (A.reverse_price x).symm)
  motion := by
    filter_upwards [A.motion,A.price_pos,A.unit_limit.eventually_ne A.active] with x h hp hv
    rw [A.reverse_price,joint_swap,h]
    change _ = (A.price x)⁻¹*(A.f (A.current x))⁻¹*(A.price x*A.f (A.current x)*_)
    change A.f (A.current x) ≠ 0 at hv
    field_simp

theorem swap_price (x) : A.swap.price x = (A.price x)⁻¹ := A.reverse_price x

end Sheet
end Hilbert16.Interior.Scene


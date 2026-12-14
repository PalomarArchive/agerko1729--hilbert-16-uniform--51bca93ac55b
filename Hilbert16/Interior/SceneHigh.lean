module

public import Hilbert16.Interior.SceneHighLists
public import Hilbert16.Interior.SceneActionDomain

@[expose] public section

/-! # Variation bounds in action time by signed fast profiles -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene.High
open Dulac Diagonal Hilbert16.Interior.Scene.Affine
variable {d : ℕ} (U : Generic (RegularField d))

structure Data where
  t : Reading d
  w : Reading d
  b : Bool
  frame : LocalFrame U w t b
  smooth : ∀ᶠ x in U.tested, Smooth t x ∧ Smooth w x
  Q : FiniteSpace
  m : ℕ
  n : ℕ
  a : RegularField d → W Q.X m n
  u : Fin m → ℚ
  r : Fin n → ℚ
  β : Fin n → ℚ
  p : Q.X
  limit : Tendsto (fun x => current u r β (a x.1) (t x) (Real.log (w x))) U.tested (𝓝 ((p,0),0))
  e : Bool
  γ : RegularField d → ℝ
  pos : ∀ᶠ x in U.tested, 0 < w x
  high : Tendsto (fun x => (w x)⁻¹) U.tested (𝓝 0)
  small : Tendsto (fun x => γ x.1/w x) U.tested (𝓝 0)
  slow : ∀ i, u i ≠ 0
  quick : ∀ i, r i ≠ 0
  F : W Q.X m n → ℝ
  analytic : AnalyticAt ℝ F ((p,0),0)
  motion : ∀ᶠ x in U.tested,
    let y := current u r β (a x.1) (t x) (Real.log (w x))
    speed t x (x.1.V x.2) = (sign e*(1+γ x.1/w x)+(F y-F (reset y)))*speed w x (x.1.V x.2)

namespace Data
variable {U} (A : Data U)

def atPoint (x : Point (RegularField d)) := current A.u A.r A.β (A.a x.1) (A.t x) (Real.log (A.w x))
def err (x : Point (RegularField d)) := A.F (A.atPoint x)-A.F (reset (A.atPoint x))
def angle (x : Point (RegularField d)) := sign A.e*(1+A.γ x.1/A.w x)
def dev (x : Point (RegularField d)) := A.t x-base A.e (A.γ x.1) (A.w x)
def V (x : Point (RegularField d)) := oriented A.b x.1.V x.2
def log := Real.log ∘ A.w

theorem relation : ∀ᶠ x in U.tested, speed A.t x (A.V x) = (A.angle x+A.err x)*speed A.w x (A.V x) :=
  A.motion.mono fun _ h => orient_speed h A.b

theorem error_limit : Tendsto A.err U.tested (𝓝 0) := by
  have h := A.analytic.continuousAt.tendsto
  have hr := (h.comp A.limit).sub (h.comp (A.limit.fst_nhds.prodMk_nhds tendsto_const_nhds))
  rw [sub_self] at hr
  exact hr

theorem jacobian : ∀ᶠ x in U.tested, Smooth A.dev x ∧ Smooth A.log x ∧ ∀ v,
    speed A.dev x v = speed A.t x v-A.angle x*speed A.w x v ∧
    speed A.log x v = (A.w x)⁻¹*speed A.w x v := by
  filter_upwards [A.smooth,A.pos] with x hs hp
  have ha : Smooth A.log x := hs.2.log hp.ne'
  have hb : Smooth A.dev x := hs.1.sub ((hs.2.add (ha.const_mul (A.γ x.1))).const_mul (sign A.e))
  refine ⟨hb,ha,fun v => ?_⟩
  have he : speed A.log x v = (A.w x)⁻¹*speed A.w x v :=
    hs.2.change (f := fun _ => Real.log) (Real.hasDerivAt_log hp.ne')
  refine ⟨speed_of_path hb ?_,he⟩
  have ht := (hs.1.deriv v).sub (((hs.2.deriv v).add ((ha.deriv v).const_mul (A.γ x.1))).const_mul (sign A.e))
  exact ht.congr_deriv (by rw [he]; unfold angle; ring)

theorem dev_speed : ∀ᶠ x in U.tested, Smooth A.dev x ∧ speed A.dev x (A.V x) = A.err x*speed A.w x (A.V x) := by
  filter_upwards [A.jacobian,A.relation] with x hs he
  exact ⟨hs.1,by rw [(hs.2.2 _).1,he]; ring⟩

theorem centered : LocalFrame U A.w A.dev A.b := by
  have ha := A.frame.clock
  have hb := (A.frame.state.pair ha).pair ((Realized.parameter U A.γ).pair (ha.log A.pos))
  have hz : Realized U A.dev := hb.map (v := fun w : Plane × Plane => w.1.1-sign A.e*(w.1.2+w.2.1*w.2.2))
    (Bridge.Code.first.fst.sub ((Bridge.Code.const _).mul (Bridge.Code.first.snd.add (Bridge.Code.second.fst.mul Bridge.Code.second.snd))))
    fun _ => (analyticAt_fst.comp analyticAt_fst).sub (analyticAt_const.mul ((analyticAt_snd.comp analyticAt_fst).add
      ((analyticAt_fst.comp analyticAt_snd).mul (analyticAt_snd.comp analyticAt_snd))))
  refine ⟨ha,hz,A.frame.vertical,A.frame.inc,?_⟩
  filter_upwards [A.frame.cross,A.jacobian] with x hc hh
  obtain ⟨v,h₁,h₂⟩ := hc
  exact ⟨v,h₁,by rw [(hh.2.2 _).1,h₁,mul_zero,sub_zero]; exact h₂⟩

theorem primitive {M : ℝ} (he : ∀ᶠ x in U.tested, |A.err x| ≤ M*‖(A.atPoint x).2‖) :
    ∃ g : Reading d, Tendsto g U.tested (𝓝 0) ∧ ∀ᶠ x in U.tested, Smooth A.dev x ∧ Smooth g x ∧
      |speed A.dev x (A.V x)| ≤ speed g x (A.V x) := by
  let z := fun x => speed A.w x (A.V x)
  have h := ((A.small.const_add 1).const_mul (sign A.e)).add A.error_limit
  simp only [add_zero,mul_one] at h
  have hv (i) : ∃ l : ℝ, l ≠ 0 ∧ Tendsto
      (fun x => ((A.r i:ℝ)*speed A.t x (A.V x)+(A.β i:ℝ)*speed A.log x (A.V x))/z x) U.tested (𝓝 l) := by
    refine ⟨(A.r i:ℝ)*sign A.e,mul_ne_zero (by exact_mod_cast A.quick i) (Action.sign_nonzero _),?_⟩
    have hh := (h.const_mul (A.r i:ℝ)).add (A.high.const_mul (A.β i:ℝ))
    rw [mul_zero,add_zero] at hh
    refine hh.congr' ?_
    filter_upwards [A.relation,A.jacobian,A.frame.inc] with x hx he hz
    rw [hx,(he.2.2 _).2,eq_div_iff (show z x ≠ 0 from hz.ne')]
    unfold angle z
    ring
  obtain ⟨g,hg,hb⟩ := fast_primitive A.r A.β A.a A.t A.log A.limit.snd_nhds
    ((A.smooth.and (A.jacobian.and A.frame.inc)).mono fun _ h => ⟨h.1.1,h.2.1.2.1,h.2.2⟩) hv M
  refine ⟨g,hg,?_⟩
  filter_upwards [hb,he,A.dev_speed,A.frame.inc] with x hb he hs hi
  refine ⟨hs.1,hb.1,?_⟩
  rw [hs.2,abs_mul,abs_of_pos (show 0 < speed A.w x (A.V x) from hi)]
  exact (mul_le_mul_of_nonneg_right he hi.le).trans hb.2

end Data
end Hilbert16.Interior.Scene.High

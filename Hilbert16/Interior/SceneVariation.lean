module

public import Hilbert16.Interior.SceneExchange

@[expose] public section

/-! # Bounding endpoint displacement by a signed monotone primitive -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Dulac

variable {α : Type} {V : Plane → Plane} {S : Set Plane} {p : α} {x y : Plane} {f g : Point α → ℝ}

theorem run_compare (hr : Surface.Runs V S x y)
    (he : ∀ z ∈ S, Smooth f (p,z) ∧ Smooth g (p,z) ∧ speed f (p,z) (V z) ≤ speed g (p,z) (V z)) :
    f (p,y)-f (p,x) ≤ g (p,y)-g (p,x) := by
  obtain ⟨T,γ,hT,rfl,rfl,hγ⟩ := hr
  let h := fun t => g (p,γ t)-f (p,γ t)
  have hh (t) (ht : t ∈ Icc 0 T) : ∃ a, 0 ≤ a ∧ HasDerivAt h a t := by
    obtain ⟨hv,hw⟩ := hγ t ht
    obtain ⟨hf,hg,hs⟩ := he _ hw
    exact ⟨_,sub_nonneg.mpr hs,(hg.hasFDerivAt.comp_hasDerivAt t hv).sub (hf.hasFDerivAt.comp_hasDerivAt t hv)⟩
  have hm : MonotoneOn h (Icc 0 T) := monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun t ht => (hh t ht).choose_spec.2.continuousAt.continuousWithinAt)
    (fun t ht => (hh t (interior_subset ht)).choose_spec.2.differentiableAt.differentiableWithinAt)
    (fun t ht => by obtain ⟨a,ha,he⟩ := hh t (interior_subset ht); rw [he.deriv]; exact ha)
  have he := hm (left_mem_Icc.mpr hT.le) (right_mem_Icc.mpr hT.le) hT.le
  unfold h at he
  linarith

theorem run_variation (hr : Surface.Runs V S x y)
    (he : ∀ z ∈ S, Smooth f (p,z) ∧ Smooth g (p,z) ∧ |speed f (p,z) (V z)| ≤ speed g (p,z) (V z)) :
    |f (p,y)-f (p,x)| ≤ g (p,y)-g (p,x) := by
  have hp := run_compare hr (fun u hu => ⟨(he u hu).1,(he u hu).2.1,(le_abs_self _).trans (he u hu).2.2⟩)
  have hn : -f (p,y) - -f (p,x) ≤ g (p,y)-g (p,x) := by
    refine run_compare (f := fun x => -f x) hr fun u hu => ?_
    obtain ⟨hf,hg,hh⟩ := he u hu
    refine ⟨hf.neg,hg,?_⟩
    have h : speed (fun x => -f x) (p,u) (V u) = -speed f (p,u) (V u) :=
      speed_of_path hf.neg (hf.deriv (V u)).neg
    rw [h]
    exact (neg_le_abs _).trans hh
  exact abs_le.mpr ⟨by linarith,hp⟩

variable {d : ℕ} {U : Generic (RegularField d)} (A : Sheet U)

namespace Sheet

theorem price_deriv {x : Point (RegularField d)} (ht : Smooth A.t x) (hv : Smooth A.v x) :
    Smooth A.price x ∧ ∀ v, speed A.price x v =
      A.price x*((A.l:ℝ)*speed A.t x v+(A.k:ℝ)*speed A.v x v) := by
  have hs : Smooth A.price x :=
    ((ht.const_mul (A.l:ℝ)).add (hv.const_mul (A.k:ℝ))).exp.const_mul (A.B x.1)
  refine ⟨hs,fun v => speed_of_path hs ?_⟩
  have h := (((ht.deriv v).const_mul (A.l:ℝ)).add ((hv.deriv v).const_mul (A.k:ℝ))).exp.const_mul (A.B x.1)
  exact h.congr_deriv (by simp [path_zero,mul_assoc,price])

theorem primitive (hl : A.l ≠ 0) (hp : Tendsto A.price U.tested (𝓝 0)) :
    ∃ g : Reading d, Tendsto g U.tested (𝓝 0) ∧ ∀ᶠ x in U.tested, Smooth A.v x ∧ Smooth g x ∧
      |speed A.v x (oriented A.dir x.1.V x.2)| ≤ speed g x (oriented A.dir x.1.V x.2) := by
  have hn : (A.l:ℝ) ≠ 0 := by exact_mod_cast hl
  let c := (|A.f (A.point,0)|+1)/(A.l:ℝ)
  let g := fun x => c*A.price x
  have hg : Tendsto g U.tested (𝓝 0) := by simpa only [mul_zero] using hp.const_mul c
  have hs : Tendsto A.ratio U.tested (𝓝 0) := by
    have h := hp.mul A.unit_limit
    rw [zero_mul] at h
    exact h
  have ha := ((hs.const_mul (A.k:ℝ)).const_add (A.l:ℝ)).const_mul c
  have he : |A.f (A.point,0)| < c*((A.l:ℝ)+(A.k:ℝ)*0) := by simp [c,hn]
  have hm := A.unit_limit.abs.eventually_lt ha he
  refine ⟨g,hg,?_⟩
  filter_upwards [A.smooth,A.slope A.dir,A.frame.inc,A.price_pos,hm] with x hd hv ht hp hf
  let v := oriented A.dir x.1.V x.2
  obtain ⟨ha,hb⟩ := A.price_deriv hd.1 hd.2
  have he : Smooth g x := ha.const_mul c
  have hr : speed g x v = c*speed A.price x v := speed_of_path he ((ha.deriv v).const_mul c)
  refine ⟨hd.2,he,?_⟩
  rw [hr,hb,hv,abs_mul,abs_of_pos ht,ratio,abs_mul,abs_of_pos hp]
  have h := mul_le_mul_of_nonneg_left hf.le (mul_nonneg hp.le ht.le)
  simp only [Function.comp_apply,ratio] at h
  convert h using 1 <;> ring

end Sheet
end Hilbert16.Interior.Scene


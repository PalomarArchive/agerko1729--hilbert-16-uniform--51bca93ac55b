module

public import Hilbert16.Interior.PoleBins
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

/-! # The Euler equation in a comparable bin -/

noncomputable section
open Set
namespace Hilbert16.Interior.Base

variable {α ι : Type} [Fintype ι] {ε : ℝ}

theorem side_rate (e : Bool) (r x : ℝ) : HasDerivAt (side e r) (if e then 1 else -1) x := by
  cases e
  · exact (hasDerivAt_id x).const_sub _
  exact (hasDerivAt_id x).sub_const _

theorem side_ne {e : Bool} {r x : ℝ} (h : 0 < side e r x) : x-r ≠ 0 :=
  abs_pos.mp ((side_abs h) ▸ h)

theorem Radius.rate (S : Radius α) (p : α) (e : Bool) {r x : ℝ} (h : 0 < side e r x) :
    HasDerivAt (fun t => S.eval p (side e r t)) ((S.weight:ℝ)*S.eval p (side e r x)/(x-r)) x := by
  have hh := (Real.hasDerivAt_rpow_const (p := (S.weight:ℝ)) (Or.inl h.ne')).comp x (side_rate e r x)
  have he : side e r x = (if e then 1 else -1)*(x-r) := by cases e <;> simp [side]
  have ht : (S.weight:ℝ)*S.eval p (side e r x)/(x-r) =
      S.scale p*((S.weight:ℝ)*(side e r x)^((S.weight:ℝ)-1)*(if e then 1 else -1)) := by
    unfold Radius.eval
    rw [Real.rpow_sub_one h.ne']
    field_simp [side_ne h]
    rw [he]
    ring
  rw [ht]
  exact hh.const_mul _

end Hilbert16.Interior.Base

namespace Hilbert16.Interior.Poles
open Scalar Base

variable {m : ℕ} {x t w : ℝ}

theorem state_motion {s u : ℝ → ℝ} {ds du : ℝ}
    (hs : HasDerivAt s ds x) (hu : HasDerivAt u du x) (hp : 0 < s x) :
    HasDerivAt (fun x => state (s x) t w (u x)) ((du*s x-u x*ds)/(s x)^2/w) x :=
  ((hu.div hs hp.ne').sub_const t).div_const w

theorem scaled_equation {s u : ℝ → ℝ} {γ τ du : ℝ} {a b : Coeff m}
    (hn : τ ≠ 0) (hs : HasDerivAt s (γ*s x/τ) x) (hu : HasDerivAt u du x)
    (hp : 0 < s x) (hw : 0 < w) (he : poly a (u x) = poly b (u x)*du) :
    let v := fun x => state (s x) t w (u x)
    DifferentiableAt ℝ v x ∧ poly (binNum a b τ γ (↑(s x*t)) (↑(s x*w))) (v x) =
      poly (denominatorAt b (↑(s x*t)) (↑(s x*w))) (v x) * (τ*deriv v x:ℝ) := by
  have hd := state_motion (t := t) (w := w) hs hu hp
  have hv := state_restore (u := u x) (t := t) hp hw
  have hr : τ * ((du*s x-u x*(γ*s x/τ))/(s x)^2/w) = (τ*du-γ*u x)/(s x*w) := by
    field_simp
  refine ⟨hd.differentiableAt,?_⟩
  rw [hd.deriv,hr]
  simp only [Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_mul]
  exact bin_equation (by exact_mod_cast hv.symm) he

end Hilbert16.Interior.Poles

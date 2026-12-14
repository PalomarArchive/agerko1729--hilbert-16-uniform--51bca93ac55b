module

public import Hilbert16.Expansion.Normalization

@[expose] public section

/-! Stability of isolation under a change of background (§5.23). -/

noncomputable section
open Filter Topology
namespace Hilbert16.Expansion

variable {X : Type*} {l : Filter X} {V : X → ℝ} {f g S Z W : X → ℂ}

theorem Bounded.subexp (h : Bounded l f) (hv : ∀ᶠ x in l, 0 ≤ V x) :
    Subexponential l V f := by
  obtain ⟨B,h⟩ := h
  intro c hc
  refine ⟨B,?_⟩
  filter_upwards [h,hv] with x hx hv
  exact hx.trans ((by linarith [Real.add_one_le_exp B] : B ≤ Real.exp B).trans
    (Real.exp_le_exp.mpr (by linarith [mul_nonneg hc.le hv])))

theorem Decays.exp_sub_one (h : Decays l V f) (hv : Tendsto V l atTop) :
    Decays l V (fun x => Complex.exp (f x) - 1) := by
  have hu := (Metric.tendsto_nhds.mp (h.tendsto hv)) 1 one_pos
  obtain ⟨c,hc,B,h⟩ := h
  refine ⟨c,hc,Real.log 2+B,?_⟩
  filter_upwards [hu,h] with x hx hy
  rw [dist_zero_right] at hx
  refine (Complex.norm_exp_sub_one_le hx.le).trans ?_
  rw [add_sub_assoc,Real.exp_add,Real.exp_log (by norm_num)]
  exact mul_le_mul_of_nonneg_left hy (by norm_num)

/-- Isolation survives the exponential normalization by the glued
scale. The outer branch may grow subexponentially in the cost. -/
theorem Decays.correct_exponent (hv : Tendsto V l atTop)
    (h : Decays l V (fun x => Complex.exp (Z x) * g x - S x))
    (he : Decays l V (W-Z)) (hs : Subexponential l V S) :
    Decays l V (fun x => Complex.exp (W x) * g x - S x) := by
  let u := fun x => Complex.exp (W x - Z x)
  have hh : Decays l V (u-1) := he.exp_sub_one hv
  have hu : Approaches l u 1 := hh.tendsto hv
  have hb := hu.bounded ⟨1,Eventually.of_forall fun x => by simp⟩
  have h₀ := hv.eventually (eventually_ge_atTop 0)
  have hx := (h.mul_subexponential (hb.subexp h₀)).add (hh.mul_subexponential hs) h₀
  have eqn : (fun x => Complex.exp (Z x) * g x - S x) * u + (u-1)*S =
      (fun x => Complex.exp (W x) * g x - S x) := by
    ext x
    have hm : u x * Complex.exp (Z x) = Complex.exp (W x) := by
      unfold u
      rw [← Complex.exp_add,sub_add_cancel]
    simp only [Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Pi.one_apply,← hm]
    ring
  rwa [eqn] at hx

end Hilbert16.Expansion

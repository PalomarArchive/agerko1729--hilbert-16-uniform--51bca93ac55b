module

public import Hilbert16.Insertion.Records
public import Hilbert16.Flags.GraphLanguage

@[expose] public section

/-!
# A regular zero graph as a derivative centre of order two

This lets the ordinary restriction rule of a signed
algebra cover the regular width solve without a new
algebraic operation.
-/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.Square
open Elimination
variable {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {f : V × ℝ → ℝ} {p : V × ℝ}

theorem first (h : DifferentiableAt ℝ f p) : vertical f 1 p = fderiv ℝ f p (0,1) := by
  simpa only [vertical_zero] using vertical_succ (m := 0) (f := f) (by rw [vertical_zero]; exact h)

theorem square_first (h : AnalyticAt ℝ f p) : vertical (f*f) 1 p = 2 * (f p * vertical f 1 p) := by
  rw [first (h.differentiableAt.mul h.differentiableAt),first h.differentiableAt,
    (h.differentiableAt.hasFDerivAt.mul h.differentiableAt.hasFDerivAt).fderiv]
  simp only [add_apply,smul_apply,smul_eq_mul]
  ring

theorem square_second (h : AnalyticAt ℝ f p) :
    vertical (f*f) 2 p = 2 * (f p * vertical f 2 p + vertical f 1 p * vertical f 1 p) := by
  have hj := (analytic_vertical h 1).differentiableAt
  have he : vertical (f*f) 1 =ᶠ[𝓝 p] (2:ℝ) • (f * vertical f 1) :=
    h.eventually_analyticAt.mono fun _ h => square_first h
  have hk := ((h.differentiableAt.hasFDerivAt.mul hj.hasFDerivAt).const_smul (2:ℝ)).congr_of_eventuallyEq he
  rw [vertical_succ hk.differentiableAt,vertical_succ hj,hk.fderiv,first h.differentiableAt]
  simp only [smul_apply,add_apply,smul_eq_mul]

variable {B : Box} {A : B.Axis} {F : B.Scalar} {g : B.Y → ℝ} {c : ℝ}

theorem contacts (hl : B.Limits F g) (hz : Tendsto F B.ranges (𝓝 0)) (hc : c ≠ 0)
    (hd : Tendsto (vertical (A.field F) 1) (A.rest.ranges ×ˢ 𝓝 A.t) (𝓝 c)) :
    Nonempty (A.Contacts (F*F) 2) := by
  let f := A.field F
  have ha := A.analytic_field hl
  have h₀ : Tendsto f (A.rest.ranges ×ˢ 𝓝 A.t) (𝓝 0) := hz.comp A.put_limit
  have h₂ := A.vertical_limit hl 2
  change Nonempty (Contact A.rest.ranges (f*f) A.t 2)
  refine exists_contact le_rfl (g := 2*(c*c)) (by exact mul_ne_zero two_ne_zero (mul_ne_zero hc hc))
    (ha.mono fun _ h => h.mul h) ?_ ?_
  · have ht := ((h₀.mul h₂).add (hd.mul hd)).const_mul 2
    rw [zero_mul,zero_add] at ht
    exact ht.congr' (ha.mono fun _ h => (square_second h).symm)
  intro j hj
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
  · rw [vertical_zero]
    have hh := h₀.mul h₀
    rw [mul_zero] at hh
    exact hh
  have ht := (h₀.mul hd).const_mul 2
  rw [zero_mul,mul_zero] at ht
  exact ht.congr' (ha.mono fun _ h => (square_first h).symm)

end Hilbert16.Insertion.Square

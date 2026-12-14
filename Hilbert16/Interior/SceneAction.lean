module

public import Hilbert16.Interior.SceneFlat

@[expose] public section

/-! # The signed action and detuning for a diverging gain -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene.Action
open Dulac Diagonal

variable {α Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {n : ℕ} {r : Fin n → ℚ}
  {l : ℚ} {b : Space Q n → ℝ} {p : Q} (D : Correction r l b p)
  (U : Generic α) (a : α → Space Q n) (B : α → ℝ) (t : Point α → ℝ)

def gain (l : ℚ) (B : α → ℝ) (t : Point α → ℝ) (x : Point α) := B x.1*Real.exp ((l:ℝ)*t x)

theorem sign_sq (e : Bool) : sign e ^ 2 = 1 := by cases e <;> norm_num [sign]
theorem sign_nonzero (e : Bool) : sign e ≠ 0 := by cases e <;> norm_num [sign]

theorem sign_positive {x : ℝ} (h : x ≠ 0) : ∃ e, 0 < sign e*x := by
  rcases lt_or_gt_of_ne h with h|h
  · exact ⟨false,by simpa [sign] using h⟩
  exact ⟨true,by simpa [sign] using h⟩

theorem analytic_ratio (hl : l ≠ 0) : AnalyticAt ℝ D.ratio (p,0) ∧ D.ratio (p,0) = 0 := by
  have hz := (D.shifted hl).self_of_nhds.2
  have hn := D.near.self_of_nhds.nonzero
  change D.denominator (p,0) + D.R (p,0) ≠ 0 at hn
  rw [hz,add_zero] at hn
  have ha : AnalyticAt ℝ D.denominator (p,0) :=
    (analyticAt_const.mul (D.analytic_H.comp_of_eq (analyticAt_fst.prod analyticAt_const) rfl)).mul
      (analyticAt_const.mul D.analytic_g).rexp'
  exact ⟨D.analytic_R.div ha hn,by simp [Correction.ratio,hz]⟩

structure Data where
  active : l ≠ 0
  point : Tendsto (Damping.arg r a t) U.tested (𝓝 (p,0))
  e : Bool
  k : α → ℝ
  γ : α → ℝ
  positive : ∀ᶠ x in U.tested, 0 < k x.1
  coefficient : ∀ p, sign e*k p = B p*D.H (zeroProfiles (a p))
  invariant : ∀ᶠ x in U.tested, γ x.1 = D.gamma (a x.1) (sign e) (B x.1) (t x)
  big : Tendsto (fun x => (gain l B t x)⁻¹) U.tested (𝓝 0)

theorem exists_data (hl : l ≠ 0) (ht : Tendsto (Damping.arg r a t) U.tested (𝓝 (p,0)))
    (hp : ∀ᶠ x in U.tested, 0 < B x.1) (hg : Tendsto (fun x => (gain l B t x)⁻¹) U.tested (𝓝 0)) :
    Nonempty (Data D U a B t) := by
  have hh : D.H (p,0) ≠ 0 := by
    have hn := D.near.self_of_nhds.nonzero
    intro hh
    simp [Correction.unit,divisor,zeroProfiles,hh,(D.shifted hl).self_of_nhds.2] at hn
  obtain ⟨e,he⟩ := sign_positive hh
  obtain ⟨R,hR⟩ := invariant_at D
  let k := fun x => B x*(sign e*D.H (zeroProfiles (a x)))
  let γ := fun x => sign e*(B x*R (a x))/(l:ℝ)
  refine ⟨⟨hl,ht,e,k,γ,?_,?_,?_,hg⟩⟩
  · have hm := D.analytic_H.continuousAt.tendsto.comp (ht.fst_nhds.prodMk_nhds tendsto_const_nhds)
    exact (hp.and ((hm.const_mul (sign e)).eventually_const_lt he)).mono fun _ h => mul_pos h.1 h.2
  · intro z
    unfold k
    cases e <;> simp [sign]
  filter_upwards [ht.eventually hR] with x hx
  unfold γ
  rw [← hx (a x.1) (t x) rfl]
  simp [Correction.gamma,Correction.invariant,mul_assoc]

namespace Data
variable {D U a B t} (A : Data D U a B t)

def w (x : Point α) := D.action (a x.1) (A.k x.1) (t x)
def ratio (x : Point α) := A.γ x.1/A.w x

theorem pos : ∀ᶠ x in U.tested, 0 < A.w x := A.positive.mono fun _ h => D.action_positive _ h _

theorem unit : ∀ᶠ x in U.tested, gain l B t x*D.unit (Damping.arg r a t x) =
    (l:ℝ)*sign A.e*(A.w x+A.γ x.1) := by
  filter_upwards [A.invariant] with x hx
  rw [hx]
  exact D.unit_eq _ A.active (sign_sq _) (A.coefficient _) _

theorem detune : ∀ᶠ x in U.tested, A.ratio x = D.ratio (Damping.arg r a t x) := by
  filter_upwards [A.positive,A.invariant] with x hp hx
  rw [ratio,hx]
  exact D.ratio_eq _ A.active (sign_sq _) hp (A.coefficient _) _

theorem limit : Tendsto A.ratio U.tested (𝓝 0) := by
  obtain ⟨ha,he⟩ := analytic_ratio D A.active
  rw [← he]
  exact (ha.continuousAt.tendsto.comp A.point).congr' (A.detune.mono fun _ h => h.symm)

theorem inv_limit : Tendsto (fun x => (A.w x)⁻¹) U.tested (𝓝 0) := by
  let b := fun y => D.unit y-D.R y
  have hn : b (p,0) ≠ 0 := by
    simpa [b,(D.shifted A.active).self_of_nhds.2] using D.near.self_of_nhds.nonzero
  have ha := (D.analytic_unit.sub D.analytic_R).continuousAt.tendsto.comp A.point
  have hh := ((A.big.const_mul ((l:ℝ)*sign A.e)).div ha hn)
  simp only [mul_zero,zero_div] at hh
  refine hh.congr' (.of_forall fun x => ?_)
  have he := D.base_eq (a x.1) (A.coefficient x.1) (t x)
  have h₀ : (l:ℝ)*sign A.e ≠ 0 := mul_ne_zero (by exact_mod_cast A.active) (sign_nonzero _)
  let y := Damping.arg r a t x
  change (l:ℝ)*sign A.e*(gain l B t x)⁻¹ / (D.denominator y+D.R y-D.R y) = (A.w x)⁻¹
  change gain l B t x*D.denominator y = (l:ℝ)*sign A.e*A.w x at he
  rw [add_sub_cancel_right,div_eq_mul_inv,mul_assoc,← mul_inv,he,mul_inv,← mul_assoc,mul_inv_cancel₀ h₀,one_mul]

theorem high (q : ℝ) (hq : 0 < q) : ∀ᶠ x in U.tested, q < A.w x := by
  filter_upwards [A.pos,A.inv_limit.eventually_lt_const (inv_pos.mpr hq)] with x hp hi
  exact (inv_lt_inv₀ hp hq).mp hi

end Data
end Hilbert16.Interior.Scene.Action


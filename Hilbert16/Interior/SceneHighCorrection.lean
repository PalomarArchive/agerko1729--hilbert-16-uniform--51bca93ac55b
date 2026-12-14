module

public import Hilbert16.Interior.SceneHighLabel
public import Hilbert16.Interior.SceneActionFrame

@[expose] public section

/-! # From a diverging pure action to an additive fast residual -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene.Split
open Dulac Diagonal Hilbert16.Interior.Scene.Affine
variable {d : ℕ} {U : Generic (RegularField d)} (A : Sheet U)

abbrev D₁ := Correction (u A) (-A.k) (base A) A.point
def original (x : RegularField d) := (target A x).1
abbrev Record (D : D₁ A) := Action.Data D U (original A) A.swap.B A.v

theorem reverse_gain (hl : A.l = 0) (x) : Action.gain (-A.k) A.swap.B A.v x = A.swap.price x := by
  change _ = A.swap.B x.1*Real.exp (((-A.k:ℚ):ℝ)*A.v x + ((-A.l:ℚ):ℝ)*A.t x)
  simp [Action.gain,hl]

variable (D : D₁ A)

theorem record (hl : A.l = 0) (hk : A.k ≠ 0) (ht : Tendsto A.price U.tested (𝓝 0)) :
    Nonempty (Record A D) := by
  refine Action.exists_data _ _ _ _ _ (neg_ne_zero.mpr hk) (pure_limit A) A.swap.positive (ht.congr' ?_)
  exact .of_forall fun x => by dsimp only; rw [reverse_gain A hl,A.swap_price,inv_inv]

variable (G : Record A D)

def high (w : Y A) := sign G.e*(1+D.ratio (recover A D w).1)/factor A D w

theorem analytic_high : AnalyticAt ℝ (high A D G) ((A.point,0),0) := by
  have hh := (Action.analytic_ratio D G.active).1
  have ha := hh.comp_of_eq (analyticAt_fst.comp (analytic_recover A D)) (by simp [anchor])
  have hn : factor A D ((A.point,0),0) ≠ 0 := by simp [factor,anchor,joined_zero,A.active]
  exact (analyticAt_const.mul (analyticAt_const.add ha)).div (analytic_factor A D) hn

theorem physical (x : Point (RegularField d)) : Damping.arg (u A) (original A) A.v x = (current A x).1 :=
  pure A x

theorem high_motion (hl : A.l = 0) :
    ∀ᶠ x in U.tested, let y := shift A D (current A x)
      speed A.t x (x.1.V x.2) = (sign G.e*(1+G.ratio x)+(high A D G y-high A D G (reset y)))*
        speed G.w x (x.1.V x.2) := by
  have hf := (A.analytic.continuousAt.tendsto.comp (limit A).fst_nhds).eventually_ne A.active
  have hs := G.speed_eq (A.smooth.mono fun _ h => h.2)
  filter_upwards [G.detune,hs,hf,(limit A).fst_nhds.eventually D.near,A.swap.motion] with x he hs hn hh hm
  let y := shift A D (current A x)
  let v := x.1.V x.2
  rw [physical] at he hs
  have h₀ : high A D G (reset y) = sign G.e*(1+G.ratio x) := by
    unfold high y
    rw [factor_reset _ _ _ hh hn,div_one,reset_recover,undo _ _ _ hh,he]
    rfl
  have h₁ : high A D G y = sign G.e*(1+G.ratio x)/(A.f (A.current x)/A.f (current A x).1) := by
    unfold high y
    rw [factor_full _ _ _ hh,undo _ _ _ hh,he]
  change speed A.t x v = A.swap.price x*(A.f (joint A.β A.r (A.a x.1) (A.v x) (A.t x)))⁻¹*speed A.v x v at hm
  rw [joint_swap,← reverse_gain _ hl] at hm
  change speed A.t x v = (sign G.e*(1+G.ratio x)+(high A D G y-high A D G (reset y)))*speed G.w x v
  rw [h₀,show ∀ u v : ℝ, u+(v-u)=v by intros; ring,h₁,div_mul_eq_mul_div,hs,hm]
  change A.f (current A x).1 ≠ 0 at hn
  simp only [base,Sheet.current,div_eq_mul_inv,mul_inv_rev,inv_inv]
  field_simp

end Hilbert16.Interior.Scene.Split

module

public import Hilbert16.Flags.MaskSense

@[expose] public section

/-! Compare the cost of an ambient jet and the damping of its
antiholomorphic error to the height of the current transition. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Implicit
variable {κ E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {l : Filter κ} {U V : κ → ℝ} {u : κ → E} {M : Masks l}

def CostsAtMost (l : Filter κ) (V U : κ → ℝ) :=
  ∃ C > 0,∀ᶠ x in l,V x ≤ C*U x

def CostsLess (l : Filter κ) (V U : κ → ℝ) :=
  ∀ C > 0,∀ᶠ x in l,V x ≤ C*U x

def Masks.Surplus (M : Masks l) (U : κ → ℝ) :=
  ∀ C : ℝ,∀ᶠ x in l,∀ d ∈ M.weights x,C*U x ≤ d

lemma CostsLess.bound (h : CostsLess l V U) : CostsAtMost l V U := ⟨1,one_pos,h 1 one_pos⟩

lemma CostsAtMost.growth (h : CostsAtMost l V U) (hv : Tendsto V l atTop)
    (hu : ExpBound l V u) : ExpBound l U u := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b,_,hb⟩ := h
  refine ⟨|a| * b,?_⟩
  filter_upwards [ha,hb,hv.eventually_ge_atTop 0] with x ha hb hv
  rw [mul_assoc]
  exact ha.trans (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_abs_self _) hv).trans
    (mul_le_mul_of_nonneg_left hb (abs_nonneg _))))

lemma growth_rate (hv : Tendsto U l atTop) (h : ExpBound l U u) : ∃ b ≤ 0,Rate l U b u := by
  obtain ⟨b,hb⟩ := h
  refine ⟨-|b|,neg_nonpos.mpr (abs_nonneg _),fun r hr => ?_⟩
  filter_upwards [hb,hv.eventually_ge_atTop 0] with x hx hv
  exact hx.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [le_abs_self b]) hv))

lemma CostsLess.slow (h : CostsLess l V U) (hv : Tendsto V l atTop)
    (hu : ExpBound l V u) : Rate l U 0 u := by
  obtain ⟨a,ha⟩ := hu
  intro r hr
  have hb : 0 < |a|+1 := by positivity
  filter_upwards [ha,h _ (div_pos (neg_pos.mpr hr) hb),hv.eventually_ge_atTop 0] with x ha hh hv
  refine ha.trans (Real.exp_le_exp.mpr ?_)
  rw [div_mul_eq_mul_div,le_div_iff₀ hb] at hh
  linarith [mul_le_mul_of_nonneg_right (le_abs_self a) hv]

lemma Masks.Surplus.flat (h : M.Surplus U) {r : ℝ} (hr : 0 < r)
    (hu : ∀ᶠ x in l,M.Damped x r ‖u x‖) (b : ℝ) : Rate l U b u := by
  intro a _
  filter_upwards [hu,h (a/r)] with x hx hw
  rcases hx with hx|⟨d,hd,hx⟩
  · rw [hx];exact Real.exp_nonneg _
  have hv := hw d hd
  rw [div_mul_eq_mul_div,div_le_iff₀ hr] at hv
  exact hx.trans (Real.exp_le_exp.mpr (by linarith))

variable [NormedSpace ℝ E] [NormedSpace ℝ F] {g q : κ → E → F} {n : ℕ}

lemma Masks.Surplus.loss (h : M.Surplus U) (hp : M.Pair n u g q) (a : ℝ) :
    Orders l U a n u (g-q) := by
  obtain ⟨hg,hq,r,hr,he⟩ := M.pair_iff.mp hp
  refine Orders.of_total ((hg.regular.and hq).mono fun _ hh => hh.1.sub hh.2) (h.flat hr ?_ a)
  filter_upwards [he] with x he
  rwa [Real.norm_of_nonneg (maskSize_nonneg ..)]

end Hilbert16.Flags.Response

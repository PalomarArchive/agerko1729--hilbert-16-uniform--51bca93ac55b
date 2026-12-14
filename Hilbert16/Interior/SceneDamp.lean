module

public import Hilbert16.Interior.SceneUnit
public import Hilbert16.Interior.SceneInvariant

@[expose] public section

/-! # The damped orientation and its independent analytic transfer data -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Diagonal

def orient (e : Bool) (q : ℚ) := if e then q else -q

theorem orient_ne {q : ℚ} (h : q ≠ 0) (e : Bool) : orient e q ≠ 0 := by cases e <;> simp [orient,h]
theorem orient_mul (e : Bool) (q : ℚ) (s : ℝ) : (orient e q:ℝ)*(sign e*s) = (q:ℝ)*s := by
  cases e <;> simp [orient,sign]

theorem orient_profiles {Q : Type} {n : ℕ} (e : Bool) (r : Fin n → ℚ) (a : Space Q n) (s : ℝ) :
    monomials (fun i => orient e (r i)) a (sign e*s) = monomials r a s := by
  simp only [monomials,orient_mul]

namespace Damping
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {n : ℕ}
  {r : Fin n → ℚ} {l : ℚ} {f : Space Q n × ℝ → ℝ} {p : Q} {y : ℝ}
  (D : Root.Normal r l f p y) (hr : ∀ i, r i ≠ 0) (e : Bool)

def force (u : KernelArg Q n) := sign e*D.coupled ((u.1,u.2.1),u.2.2)
def unit (u : Space Q n) :=
  -sign e*D.clock.unit (D.clock.inv u)*Real.exp (-(l:ℝ)*D.clock.g (D.clock.inv u))

def damp : Damped Q n where
  toBox := box (fun i => orient e (r i)) (fun i => orient_ne (hr i) e) (orient e l) (force D e)
  unit := unit D e

theorem analytic_force : AnalyticAt ℝ (force D e) (p,0,0) := analyticAt_const.mul
  (D.analytic_coupled.comp_of_eq ((analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)).prod
    (analyticAt_snd.comp analyticAt_snd)) rfl)

theorem analytic_unit : AnalyticAt ℝ (unit D e) (p,0) :=
  (analyticAt_const.mul (D.clock.analytic_unit.comp_of_eq D.clock.analytic_inv D.clock.anchor)).mul
    (analyticAt_const.mul (D.clock.analytic_g.comp_of_eq D.clock.analytic_inv D.clock.anchor)).rexp'

theorem orientation : ∃ e, 0 < -sign e*D.clock.unit (p,0) := by
  rcases lt_or_gt_of_ne D.clock.near.self_of_nhds.nonzero with h|h
  · exact ⟨true,by simpa [sign] using h⟩
  exact ⟨false,by simpa [sign] using h⟩

theorem unit_positive (h : 0 < -sign e*D.clock.unit (p,0)) : 0 < unit D e (p,0) := by
  rw [unit,D.clock.anchor]; exact mul_pos h (Real.exp_pos _)

def amount (e : Bool) (l : ℚ) (b c : ℝ) : ℝ := if l = 0 then b*(-sign e*c) else b

def clock (a : Space Q n) (s : ℝ) := sign e*D.clock.time a s

theorem input (a : Space Q n) (b s : ℝ) :
    (damp D hr e).toBox.X (a.1,a.2,b) (clock D e a s) = (warp r D.clock.g (monomials r a s)).2 := by
  unfold damp clock
  rw [box_X,orient_profiles,warp_monomials]
  rfl

theorem gain (a : Space Q n) (b s : ℝ) :
    (damp D hr e).toBox.gain (a.1,a.2,b) (clock D e a s) = b*Real.exp ((l:ℝ)*D.clock.time a s) := by
  unfold damp clock
  rw [box_gain,orient_mul]

theorem zero_invariant (h : l = 0) (a : Space Q n) (s : ℝ) :
    D.clock.invariant 1 a s = D.clock.unit (monomials r a s) := by
  simp [Correction.invariant,Correction.unit,divisor,h]

theorem coefficient (a : Space Q n) (b c s : ℝ)
    (h : D.clock.At (monomials r a s)) (hc : D.clock.invariant 1 a s = c) :
    (damp D hr e).toBox.gain (a.1,a.2,amount e l b c) (clock D e a s) *
      (if (damp D hr e).weighted then unit D e (warp r D.clock.g (monomials r a s)) else 1) =
        -sign e*(b*Real.exp ((l:ℝ)*s))*D.clock.unit (monomials r a s) := by
  rw [gain]
  by_cases hl : l = 0
  · rw [zero_invariant D hl] at hc
    simp [damp,box,orient,hl,amount,← hc]; ring
  have he : Real.exp ((l:ℝ)*D.clock.time a s)*Real.exp (-(l:ℝ)*D.clock.g (monomials r a s)) =
      Real.exp ((l:ℝ)*s) := by
    rw [← Real.exp_add,Correction.time]
    congr 1; ring
  simp only [damp,box,amount,hl,↓reduceIte,decide_eq_true (orient_ne hl e),unit,h.left]
  linear_combination -sign e*b*D.clock.unit (monomials r a s)*he

theorem velocity (a : Space Q n) (b c s z : ℝ)
    (h : D.clock.At (monomials r a s)) (hc : D.clock.invariant 1 a s = c)
    (hz : D.coupled ((a.1,0),z) = 0) :
    (damp D hr e).velocity (a.1,a.2,amount e l b c) (clock D e a s) z =
      sign e*(b*Real.exp ((l:ℝ)*s)*D.clock.unit (monomials r a s)*z +
        D.coupled (warp r D.clock.g (monomials r a s),z)) := by
  let w := warp r D.clock.g (monomials r a s)
  have hw : (a.1,w.2) = w := rfl
  rw [Damped.velocity,input]
  change sign e*D.coupled ((a.1,w.2),z) - sign e*D.coupled ((a.1,0),z) -
    (damp D hr e).toBox.gain _ _*(if (damp D hr e).weighted then unit D e (a.1,w.2) else 1)*z = _
  rw [hw,hz,coefficient D hr e a b c s h hc]
  ring

end Damping
end Hilbert16.Interior.Scene


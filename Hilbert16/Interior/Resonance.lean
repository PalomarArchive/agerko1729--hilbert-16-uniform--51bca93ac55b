module

public import Hilbert16.Interior.Correction

@[expose] public section

/-!
# Constancy of a weighted resonant term on physical passages

Here t is logarithmic time. The physical monomials in the
positive original clock become exponentials in t. We include
the weight-zero case, where R is the invariant slope.
-/

namespace Hilbert16.Interior.Diagonal

open Set Filter Function
open scoped Topology

noncomputable section

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ}
  {r : Fin n → ℚ} {l : ℚ} {b : Space P n → ℝ} {p : P}

def monomials (r : Fin n → ℚ) (x : Space P n) (t : ℝ) : Space P n :=
  (x.1,fun i => x.2 i * Real.exp ((r i:ℝ)*t))

theorem monomial_deriv (r : Fin n → ℚ) (x : Space P n) (t : ℝ) :
    HasDerivAt (monomials r x) (vector r (monomials r x t)) t := by
  refine (hasDerivAt_const _ x.1).prodMk (hasDerivAt_pi.mpr fun i => ?_)
  exact ((((hasDerivAt_id' t).const_mul (r i:ℝ)).exp.const_mul (x.2 i)).congr_deriv (by
    dsimp [monomials]; ring))

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem warp_monomials (r : Fin n → ℚ) (g : Space P n → ℝ) (x : Space P n) (t : ℝ) :
    warp r g (monomials r x t) = monomials r x (t + g (monomials r x t)) := by
  refine Prod.ext rfl (funext fun i => ?_)
  simp [monomials,warp,mul_add,Real.exp_add,mul_assoc]

namespace Correction

variable (C : Correction r l b p)

def unit (w : Space P n) := divisor l C.H C.R C.g w
def rate (w : Space P n) := 1 + lie r C.g w

structure At (w : Space P n) : Prop where
  analytic_R : AnalyticAt ℝ C.R w
  analytic_g : AnalyticAt ℝ C.g w
  left : C.inv (warp r C.g w) = w
  invariant : (l:ℝ)*C.R w + lie r C.R w = 0
  nonzero : C.unit w ≠ 0
  factor : b w = C.unit w * C.rate w
  positive : 0 < C.rate w

theorem near : ∀ᶠ w in 𝓝 (p,0), C.At w := by
  filter_upwards [C.analytic_R.eventually_analyticAt,C.analytic_g.eventually_analyticAt,C.left,C.split,C.units]
    with w ha hg hi hs hu
  have he := (eq_div_iff hu.1).mp hu.2.1
  exact ⟨ha,hg,hi,hs.2,hu.1,he.symm.trans (mul_comm ..),hu.2.2⟩

theorem origin : ∀ᶠ a in 𝓝 p, b (a,0) = (l:ℝ)*C.H (a,0) + C.R (a,0) ∧
    (l:ℝ)*C.R (a,0) = 0 := by
  have ht : Tendsto (fun a : P => (a,0)) (𝓝 p) (𝓝 ((p,0):Space P n)) :=
    continuousAt_id.prodMk continuousAt_const
  simpa [lie] using ht.eventually C.split

theorem shifted (h : l ≠ 0) : ∀ᶠ a in 𝓝 p, C.H (a,0) = b (a,0)/(l:ℝ) ∧ C.R (a,0) = 0 := by
  have hl : (l:ℝ) ≠ 0 := by exact_mod_cast h
  filter_upwards [C.origin] with a ha
  have hi := (mul_eq_zero.mp ha.2).resolve_left hl
  exact ⟨(eq_div_iff hl).mpr (by linarith [ha.1]),hi⟩

theorem analytic_unit : AnalyticAt ℝ C.unit (p,0) :=
  ((analyticAt_const.mul (C.analytic_H.comp_of_eq (analyticAt_fst.prod analyticAt_const) rfl)).mul
    (analyticAt_const.mul C.analytic_g).rexp').add C.analytic_R

def time (x : Space P n) (t : ℝ) := t+C.g (monomials r x t)

def invariant (B : ℝ) (x : Space P n) (t : ℝ) := B*Real.exp ((l:ℝ)*t)*C.R (monomials r x t)

variable {x : Space P n} {t : ℝ}

theorem time_deriv (h : C.At (monomials r x t)) :
    HasDerivAt (C.time x) (C.rate (monomials r x t)) t :=
  (hasDerivAt_id' t).add
    (h.analytic_g.differentiableAt.hasFDerivAt.comp_hasDerivAt t (monomial_deriv r x t))

theorem invariant_deriv (h : C.At (monomials r x t)) (B : ℝ) : HasDerivAt (C.invariant B x) 0 t := by
  have ha := (((hasDerivAt_id' t).const_mul (l:ℝ)).exp).const_mul B
  have hr := h.analytic_R.differentiableAt.hasFDerivAt.comp_hasDerivAt t (monomial_deriv r x t)
  refine (ha.mul hr).congr_deriv ?_
  have hi := h.invariant
  unfold lie at hi
  simp only [mul_one,comp_apply]
  linear_combination B*Real.exp ((l:ℝ)*t) * hi

theorem constant {s t : ℝ} (hst : s < t) (h : ∀ u ∈ Icc s t, C.At (monomials r x u)) (B : ℝ) :
    ∀ u ∈ Icc s t, C.invariant B x u = C.invariant B x s :=
  constant_of_derivWithin_zero
    (fun u hu => (C.invariant_deriv (h u hu) B).differentiableAt.differentiableWithinAt)
    (fun u hu => (C.invariant_deriv (h _ (Ico_subset_Icc_self hu)) B).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc hst u (Ico_subset_Icc_self hu)))

end Correction
end
end Hilbert16.Interior.Diagonal

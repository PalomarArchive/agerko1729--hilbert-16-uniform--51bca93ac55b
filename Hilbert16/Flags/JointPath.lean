module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Hilbert16.Flags.TrialMargin
public import Hilbert16.Transfer.Tree.Annulus

@[expose] public section

/-! At a given test point the logarithmic coordinates are
analytic functions of the point and the background values,
as soon as the preceding free paths are holomorphic there. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped Classical
namespace Hilbert16.Flags.Layout
variable {α Y : Type} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
  {a : α} {b b' : Fin (n+1) → ℂ → ℂ} {z : ℂ}

lemma path_eq_at (h : ∀ i,L.dep i → b i z = b' i z) (i : Fin (n+1)) :
    L.path a b i z = L.path a b' i z := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rw [L.path_rule a b,L.path_rule a b']
    exact L.rule_congr (h i) (fun j hj _ => ih j hj)

def jointPath (a : α) (g : Fin (n+1) → Y → ℂ) (i : Fin (n+1)) (w : ℂ × Y) :=
  L.path a (fun j _ => g j w.2) i w.1

lemma jointPath_at {g : Fin (n+1) → Y → ℂ} {y : Y} (h : ∀ i,L.dep i → g i y = b i z) (i : Fin (n+1)) :
    L.jointPath a g i (z,y) = L.path a b i z := L.path_eq_at (b := fun j _ => g j y) h _

lemma jointPath_dep {g : Fin (n+1) → Y → ℂ} {i : Fin (n+1)} (hi : L.dep i) :
    L.jointPath a g i = fun w => (∑ j,(L.coeff i j : ℂ) * Complex.exp (L.jointPath a g j w)) + g i w.2 := by
  funext w
  unfold jointPath
  rw [L.path_rule,rule,ite_eq_left hi]

lemma jointPath_free {g : Fin (n+1) → Y → ℂ} {i : Fin (n+1)} (hi : ¬ L.dep i) (b) :
    L.jointPath a g i = L.path a b i ∘ Prod.fst :=
  funext fun _ => L.free_path_independent _ _ _ _ hi

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {g : Fin (n+1) → Y → ℂ} {y : Y}

theorem jointPath_analytic {i : Fin (n+1)} (hg : ∀ j ≤ i,L.dep j → AnalyticAt ℂ (g j) y)
    (hf : ∀ j ≤ i,¬L.dep j → AnalyticAt ℂ (L.path a b j) z) :
    AnalyticAt ℂ (L.jointPath a g i) (z,y) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases hd : L.dep i
    · rw [L.jointPath_dep hd]
      refine (Finset.analyticAt_fun_sum _ (fun j _ => ?_)).add ((hg _ le_rfl hd).comp_of_eq analyticAt_snd rfl)
      by_cases hj : L.coeff i j = 0
      · simp only [hj,ofReal_zero,zero_mul]; exact analyticAt_const
      have hk := (L.coeff_le_child hj).trans_lt (L.child_lt hd)
      exact analyticAt_const.mul (ih j hk (fun k h => hg k (h.trans hk.le)) (fun k h => hf k (h.trans hk.le))).cexp
    rw [L.jointPath_free hd b]
    exact (hf _ le_rfl hd).comp_of_eq analyticAt_fst rfl

def jetPoint (b : Fin (n+1) → ℂ → ℂ) (t : ℝ) : ℂ × (Fin (n+1) → ℂ) :=
  ((t:ℂ),fun i => if L.dep i then b i t else 0)

lemma realPath_joint (a : α) (b : Fin (n+1) → ℂ → ℂ) (i : Fin (n+1)) :
    L.realPath a b i = (Complex.re ∘ L.jointPath a (fun j (v : Fin (n+1) → ℂ) => v j) i) ∘ L.jetPoint b := by
  funext t
  exact congrArg Complex.re (L.jointPath_at (fun j hj => ite_eq_left hj) i).symm

structure Matches (b b' : Fin (n+1) → ℂ → ℂ) (z : ℂ) : Prop where
  target : ∀ i,L.dep i → b i z = b' i z
  center : ∀ i,L.dep i → b i z.re = b' i z.re
  speed : ∀ i,L.dep i → ∃ v,HasDerivAt (fun t : ℝ => b i t) v z.re ∧ HasDerivAt (fun t : ℝ => b' i t) v z.re

variable {L} (h : L.Matches b b' z)
include h

lemma Matches.path (i : Fin (n+1)) : L.path a b i z = L.path a b' i z := L.path_eq_at h.target i

lemma Matches.ray (i : Fin (n+1)) : L.realPath a b i z.re = L.realPath a b' i z.re :=
  congrArg Complex.re (L.path_eq_at h.center i)

lemma Matches.jet : ∃ v,HasDerivAt (L.jetPoint b) v z.re ∧ HasDerivAt (L.jetPoint b') v z.re := by
  have ht (i) : ∃ v,HasDerivAt (fun t => (L.jetPoint b t).2 i) v z.re ∧
      HasDerivAt (fun t => (L.jetPoint b' t).2 i) v z.re := by
    by_cases hi : L.dep i
    · simpa [jetPoint,hi] using h.speed i hi
    simp only [jetPoint,hi,ite_false]
    exact ⟨0,hasDerivAt_const _ _,hasDerivAt_const _ _⟩
  choose v hv hu using ht
  exact ⟨_,Complex.ofRealCLM.hasDerivAt.prodMk (hasDerivAt_pi.mpr hv),
    Complex.ofRealCLM.hasDerivAt.prodMk (hasDerivAt_pi.mpr hu)⟩

theorem Matches.rate (i : Fin (n+1)) (hf : ∀ j ≤ i,¬L.dep j → AnalyticAt ℂ (L.path a b j) (z.re:ℂ)) :
    L.rate a b i z.re = L.rate a b' i z.re := by
  let g := fun j (v : Fin (n+1) → ℂ) => v j
  let F := Complex.re ∘ L.jointPath a g i
  have ha : AnalyticAt ℝ F (L.jetPoint b z.re) :=
    (Complex.reCLM.analyticAt _).comp ((L.jointPath_analytic
      (fun j _ _ => (ContinuousLinearMap.proj j : (Fin (n+1) → ℂ) →L[ℂ] ℂ).analyticAt _) hf).restrictScalars)
  have he : L.jetPoint b z.re = L.jetPoint b' z.re := by
    refine Prod.ext rfl (funext fun i => ?_)
    by_cases hi : L.dep i <;> simp [jetPoint,hi,h.center]
  obtain ⟨v,hv,hu⟩ := h.jet
  have ht := ha.differentiableAt.hasFDerivAt
  have hk := (ht.comp_hasDerivAt _ hv).deriv
  have hd := ((he ▸ ht).comp_hasDerivAt _ hu).deriv
  rw [he] at hk
  unfold Layout.rate
  rw [L.realPath_joint,L.realPath_joint]
  exact hk.trans hd.symm

end Hilbert16.Flags.Layout



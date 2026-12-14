module

public import Hilbert16.Flags.ReachedTargets

@[expose] public section

/-! The independent coordinates are the free scales and
the ordinary variables. All other scales are regenerated
through the triangular logarithmic identities. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped Classical
namespace Hilbert16.Flags.Layout
open Transfer
variable {α Y : Type} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
  (bg : Fin (n+1) → Y → ℂ) {a : α} {z : ℂ}

def regenerated (i : Fin (n+1)) (w : Point n Y) : ℂ :=
  if L.dep i then Complex.exp ((∑ j,(L.coeff i j : ℂ) * (if j < i then regenerated j w else 0)) + bg i w.2)
  else w.1 i
termination_by i.val

def rebuild (w : Point n Y) : Point n Y := (fun i => L.regenerated bg i w,w.2)

lemma regenerated_free {i : Fin (n+1)} (hi : ¬ L.dep i) (w : Point n Y) : L.regenerated bg i w = w.1 i := by
  rw [regenerated,ite_eq_right hi]

lemma regenerated_dep {i : Fin (n+1)} (hi : L.dep i) (w : Point n Y) :
    L.regenerated bg i w = Complex.exp ((∑ j,(L.coeff i j : ℂ) * L.regenerated bg j w) + bg i w.2) := by
  rw [regenerated,ite_eq_left hi]
  refine congrArg (fun u => Complex.exp (u+bg i w.2)) (Finset.sum_congr rfl (fun j _ => ?_))
  by_cases hj : L.coeff i j = 0
  · simp [hj]
  rw [ite_eq_left ((L.coeff_le_child hj).trans_lt (L.child_lt hi))]

def Balanced (w : Point n Y) : Prop := ∀ i,L.dep i →
  w.1 i = Complex.exp ((∑ j,(L.coeff i j : ℂ) * w.1 j) + bg i w.2)

theorem rebuild_balanced (w : Point n Y) : L.Balanced bg (L.rebuild bg w) :=
  fun _ hi => L.regenerated_dep bg hi w

lemma Balanced.unique {L : Layout f l n} {bg : Fin (n+1) → Y → ℂ} {w v : Point n Y} (hw : L.Balanced bg w) (hv : L.Balanced bg v)
    (he : w.2 = v.2) (hf : ∀ i,¬ L.dep i → w.1 i = v.1 i) : w = v := by
  refine Prod.ext (funext fun i => ?_) he
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases hi : L.dep i
    · rw [hw _ hi,hv _ hi,he]
      refine congrArg (fun s => Complex.exp (s+bg i v.2)) (Finset.sum_congr rfl (fun j _ => ?_))
      by_cases hj : L.coeff i j = 0
      · simp [hj]
      rw [ih _ ((L.coeff_le_child hj).trans_lt (L.child_lt hi))]
    exact hf i hi

lemma Balanced.fixed {L : Layout f l n} {bg : Fin (n+1) → Y → ℂ} {w : Point n Y} (hw : L.Balanced bg w) : L.rebuild bg w = w :=
  (L.rebuild_balanced bg w).unique hw rfl (fun _ hi => L.regenerated_free bg hi w)

def jointPoint (a : α) (w : ℂ × Y) : Point n Y := (fun i => Complex.exp (L.jointPath a bg i w),w.2)

lemma joint_balanced (a : α) (w : ℂ × Y) : L.Balanced bg (L.jointPoint bg a w) :=
  fun _ hi => congrArg Complex.exp (congrFun (L.jointPath_dep hi) w)

lemma joint_rebuild (a : α) (z : ℂ) (y v : Y) :
    L.rebuild bg ((L.jointPoint bg a (z,y)).1,v) = L.jointPoint bg a (z,v) := by
  refine (L.rebuild_balanced _ _).unique (L.joint_balanced bg _ _) rfl (fun i hi => ?_)
  simp only [rebuild,L.regenerated_free bg hi,jointPoint,L.jointPath_free hi (fun _ _ => 0),comp_apply]

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {w : Point n Y}

theorem regenerated_analytic (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) w.2) (i : Fin (n+1)) :
    AnalyticAt ℂ (L.regenerated bg i) w := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases hd : L.dep i
    · rw [funext (L.regenerated_dep bg hd)]
      refine ((Finset.analyticAt_fun_sum _ (fun j _ => ?_)).add ((hg _ hd).comp_of_eq analyticAt_snd rfl)).cexp
      by_cases hj : L.coeff i j = 0
      · simp only [hj,ofReal_zero,zero_mul];exact analyticAt_const
      exact analyticAt_const.mul (ih _ ((L.coeff_le_child hj).trans_lt (L.child_lt hd)))
    rw [funext (L.regenerated_free bg hd)]
    exact ((ContinuousLinearMap.proj i : (Fin (n+1) → ℂ) →L[ℂ] ℂ).analyticAt _).comp analyticAt_fst

theorem rebuild_analytic (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) w.2) : AnalyticAt ℂ (L.rebuild bg) w :=
  (AnalyticAt.pi (L.regenerated_analytic bg hg)).prod analyticAt_snd

theorem jointPoint_analytic {v : Y} {b : Fin (n+1) → ℂ → ℂ}
    (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) v) (hf : ∀ j,¬L.dep j → AnalyticAt ℂ (L.path a b j) z) :
    AnalyticAt ℂ (L.jointPoint bg a) (z,v) :=
  (AnalyticAt.pi fun _ => (L.jointPath_analytic (fun j _ => hg j) (fun j _ => hf j)).cexp).prod analyticAt_snd

theorem TargetFamily.Reaches.point {β : Type} {m : Filter β} {B : ℝ} {L : Layout f l n} {bg : Fin (n+1) → Y → ℂ} {P : L.TargetFamily m B (Y := Y)}
    {x : β} {y v : Y} (h : P.Reaches bg x y v) : P.point x = L.jointPoint bg (P.anchor x) (P.place x,P.ord x) :=
  Prod.ext (funext fun i => congrArg Complex.exp (L.jointPath_at h.target i).symm) rfl

end Hilbert16.Flags.Layout



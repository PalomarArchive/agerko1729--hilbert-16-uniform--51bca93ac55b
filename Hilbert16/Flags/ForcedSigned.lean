module

public import Hilbert16.Flags.BackgroundTerm

@[expose] public section

/-! Exact derivatives with moving dependent scales remain in
the signed complex transfer algebra at every finite order. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α Y : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {bg : Fin (n+1) → Y → ℂ} {y : Y} {F : Point n Y → ℂ}

theorem TestTerm.flow (hb : ∀ i,L.dep i → AnalyticAt ℂ (bg i) y) (v : Point n Y) (i : Fin (n+1)) :
    L.TestTerm bg y (L.flow bg v i) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases hi : L.dep i
    · let Q := fun j => (fun _ => (L.coeff i j:ℂ)) * L.flow bg v j
      have hq (j) : L.TestTerm bg y (Q j) := by
        by_cases hj : L.coeff i j = 0
        · have he : Q j = 0 := by funext x; simp [Q,hj]
          rw [he]; exact const 0
        exact (const (L.coeff i j)).mul (ih _ ((L.coeff_le_child hj).trans_lt (L.child_lt hi)))
      have hr := sum Finset.univ fun j _ => hq j
      let p := ContinuousLinearMap.apply ℂ ℂ v.2
      have hs : L.TestTerm bg y (fun w => fderiv ℂ (bg i) w.2 v.2) :=
        ordinary ((p.analyticAt _).comp (hb _ hi).fderiv)
      refine ((scale hi (hb _ hi)).mul (hr.add hs)).congr (.of_forall fun _ => .of_forall fun w => ?_)
      simp only [Q,Pi.mul_apply,Pi.add_apply,Finset.sum_apply,L.flow_dep bg v hi]
    rw [funext (L.flow_free bg v hi)]
    exact const _

variable [IsScalarTower ℝ ℂ Y] [ProperSpace Y]

theorem TestTerm.forced (h : L.TestTerm bg y F) (hb : ∀ i,L.dep i → AnalyticAt ℂ (bg i) y) (v : Point n Y) :
    L.TestTerm bg y (L.forced bg v F) := by
  let u : Fin (n+1) → Point n Y := fun i => (Pi.single i 1,0)
  have ht (w : Point n Y) : L.lifted bg v w = (∑ i,L.flow bg v i w • u i) + (0,v.2) := by
    ext j <;> simp [lifted,Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,u,Pi.single_apply,mul_ite]
  have he := sum Finset.univ (fun i _ => (TestTerm.flow hb v i).mul (h.gradient (u i)))
  refine (he.add (h.gradient (0,v.2))).congr (.of_forall fun _ => .of_forall fun w => ?_)
  simp only [Layout.forced,ht,map_add,map_sum,map_smul,smul_eq_mul,Finset.sum_apply,Pi.mul_apply,Pi.add_apply]

def derivatives (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ) (F : Point n Y → ℂ) : List (Point n Y) → Point n Y → ℂ
  | [] => F
  | v::vs => L.forced bg v (derivatives L bg F vs)

theorem TestTerm.derivatives (h : L.TestTerm bg y F) (hb : ∀ i,L.dep i → AnalyticAt ℂ (bg i) y) (w : List (Point n Y)) :
    L.TestTerm bg y (L.derivatives bg F w) := by
  induction w with
  | nil => exact h
  | cons v _ ih => exact ih.forced hb v

end Hilbert16.Flags.Layout

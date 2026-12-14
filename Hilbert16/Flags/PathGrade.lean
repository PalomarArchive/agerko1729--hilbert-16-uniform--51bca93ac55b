module

public import Hilbert16.Flags.ScaleGrade

@[expose] public section

/-! Uniform control of each path derivative by a
fixed power of its speed at the corresponding center. -/

noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.Layout.TargetFamily
variable {α β Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {m : Filter β} {l : Filter α} [l.NeBot] {f : Frame α} {n : ℕ} {L : Layout f l n}
  {B : ℝ} {P : L.TargetFamily m B (Y:=Y)} {bg : Fin (n+1) → Y → ℂ} {K : Set Y}
  (S : P.Attains bg K) {i j : Fin (n+1)} {N : ℕ}


include S in
theorem Attains.path_grade {y : Y}
    (h : ∀ i,L.dep i → RecedingJets m (bg i y) N (fun x => P.background x i) P.place)
    (hw : ∀ᶠ x in m,|(P.place x).im| * P.speed i x ≤ 2) :
    GradedJets m (P.grade i) N (P.fieldAt i) P.place := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases hi : L.dep i
    swap
    · exact S.free_grade hi hw N
    have hf := S.forward_bounds hw
    let H := fun j x z => (L.coeff i j:ℂ)*Complex.exp (P.fieldAt j x z)
    have he : P.fieldAt i = (∑ j,H j) + fun x => P.background x i := by
      funext x z
      simp only [Pi.add_apply,Finset.sum_apply,H,fieldAt]
      rw [L.path_rule,rule,ite_eq_left hi]
    rw [he]
    refine (GradedJets.sum _ (hf.grade i) (fun j _ => ?_)).add (GradedJets.of_receding (h i hi) (hf.grade i))
    by_cases hj : L.coeff i j = 0
    · rw [show H j = 0 by funext x z;simp [H,hj]]
      exact GradedJets.zero (hf.grade i)
    have hj' := (L.coeff_le_child hj).trans_lt (L.child_lt hi)
    have hz : ∀ᶠ x in m,|(P.place x).im| * P.speed j x ≤ 2 := by
      filter_upwards [hw,hf.sorted j hj'.le] with x hw hv
      exact (mul_le_mul_of_nonneg_left hv (abs_nonneg _)).trans hw
    exact (hf.cexp_grade hi hj (ih j hj' hz)).linear (DiscEstimate.gradient (L.coeff i j))

end Hilbert16.Flags.Layout.TargetFamily


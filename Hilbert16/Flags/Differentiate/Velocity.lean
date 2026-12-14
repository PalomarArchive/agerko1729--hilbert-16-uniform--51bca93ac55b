module

public import Hilbert16.Flags.Differentiate.Charge
public import Hilbert16.Flags.RestrictTree

@[expose] public section

/-! The derivative of a dependent rate can be expressed using
only lower monomials and analytic ordinary coefficients. -/

noncomputable section
open Set Filter Function Topology Complex
open scoped Classical
namespace Hilbert16.Flags.Layout
open Transfer Generated
variable {α Y : Type} {l : Filter α} {f : Frame α} {n q : ℕ}
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ) (v : Point n Y) {J : Set Y}

def scalarAtom (h : q ≤ n+1) (a : ℂ) := Tree.atom h 0 (fun _ : Y => a)

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] in
@[simp] lemma scalarAtom_read (h : q ≤ n+1) (a : ℂ) (w : Point n Y) :
    (scalarAtom h a).root w = a := by simp [scalarAtom,Tree.atom_root,Tree.atomFn]

def velocityTree (h : q ≤ n+1) (j : Fin (n+1)) : Tree n Y q :=
  if L.dep j then (L.scaleAtom bg h j).product
    ((Tree.sum Finset.univ (fun k : Fin (n+1) => (scalarAtom h (L.coeff j k)).product
      (if k < j then velocityTree h k else 0))).plus (Tree.atom h 0 (fun y => fderiv ℂ (bg j) y v.2)))
  else scalarAtom h (v.1 j)
termination_by j.val

omit [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] in
theorem velocityTree_read (h : q ≤ n+1) (j : Fin (n+1)) (hj : j.val ≤ q) {w : Point n Y}
    (hw : L.Balanced bg w) : (L.velocityTree bg v h j).root w = L.flow bg v j w := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    rw [velocityTree,flow]
    by_cases hd : L.dep j
    · simp only [ite_eq_left hd,Tree.product_root,Tree.plus_root,Tree.sum_root,Pi.mul_apply,Pi.add_apply,
        Finset.sum_apply,L.scaleAtom_read bg h hj hd hw,scalarAtom_read,Tree.atom_root,Tree.atomFn]
      simp only [ofAdd_zero,map_one,Pi.one_apply,one_mul]
      refine congrArg (fun z => w.1 j * (z+fderiv ℂ (bg j) w.2 v.2)) (Finset.sum_congr rfl fun k _ => ?_)
      by_cases hk : k < j
      · rw [ite_eq_left hk,ite_eq_left hk,ih k hk (by omega)]
      simp [hk]
    simp only [ite_eq_right hd,scalarAtom_read]

/-- The finite algebra needed to represent velocities. -/
inductive BuiltAtoms (h : q ≤ n+1) (J : Set Y) : Tree n Y q → Prop
  | zero : BuiltAtoms h J 0
  | atom (a : Exponent q) {g : Y → ℂ} : AnalyticOnNhd ℂ g J → BuiltAtoms h J (Tree.atom h a g)
  | product {D E} : BuiltAtoms h J D → BuiltAtoms h J E → BuiltAtoms h J (D.product E)
  | plus {D E} : BuiltAtoms h J D → BuiltAtoms h J E → BuiltAtoms h J (D.plus E)
  | sum {V : Fin (n+1) → Tree n Y q} : (∀ i,BuiltAtoms h J (V i)) → BuiltAtoms h J (Tree.sum Finset.univ V)

omit [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] in
lemma BuiltAtoms.scalar (h : q ≤ n+1) (a : ℂ) : BuiltAtoms h J (scalarAtom h a) :=
  .atom 0 (fun _ _ => analyticAt_const)

omit [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] in
theorem velocityTree_built (h : q ≤ n+1) (hg : ∀ j,L.dep j → AnalyticOnNhd ℂ (bg j) J) (j : Fin (n+1)) :
    BuiltAtoms h J (L.velocityTree bg v h j) := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    rw [velocityTree]
    split
    · rename_i hd
      refine .product (.atom _ (fun x hx => (hg j hd x hx).cexp)) (.plus (.sum (fun k => ?_)) (.atom 0 (fun x hx => ?_)))
      · refine .product (.scalar ..) ?_
        split
        · exact ih k ‹_›
        exact .zero
      exact ((ContinuousLinearMap.apply ℂ ℂ v.2).analyticAt _).comp (hg j hd x hx).fderiv
    exact .scalar ..

omit [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] in
theorem BuiltAtoms.legal {h : q ≤ n+1} {D : Tree n Y q} (hd : BuiltAtoms h J D) : D.Legal J := by
  induction hd with
  | zero => exact Tree.legal_zero J
  | atom t ha => exact Tree.legal_atom _ t ha
  | product _ _ h k => exact h.product k
  | plus _ _ h k => exact Tree.legal_sum _ (by intro i _; cases i <;> assumption)
  | sum _ h => exact Tree.legal_sum _ (fun i _ => h i)

end Hilbert16.Flags.Layout

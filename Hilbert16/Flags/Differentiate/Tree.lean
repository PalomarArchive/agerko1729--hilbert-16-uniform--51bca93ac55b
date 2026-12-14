module

public import Hilbert16.Flags.Differentiate.Velocity
public import Hilbert16.Flags.Sense
public import Hilbert16.Flags.FeedAtom

@[expose] public section

/-! Directional differentiation preserves the support at the
current level. The charge-zero child needs no velocity term. -/

noncomputable section
open Set Filter Function Topology Complex
open scoped Classical
namespace Hilbert16.Flags.Layout
open Transfer Generated
variable {α Y : Type} {l : Filter α} {f : Frame α} {n q : ℕ}
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ) (v : Point n Y) {J : Set Y}

def velocityFactor (h : q+1 ≤ n+1) (t : ℝ) : Tree n Y q :=
  (scalarAtom ((Nat.le_succ _).trans h) (-t)).product (L.velocityTree bg v ((Nat.le_succ _).trans h) (top h))

def speedBranch (h : q+1 ≤ n+1) (D D' : Tree n Y q) (t : ℝ) :=
  if t = 0 then D' else D'.plus ((L.velocityFactor bg v h t).product D)

def differentiatedTree : {q : ℕ} → Tree n Y q → (q ≤ n+1) → Tree n Y q
  | 0,.pair F,_ => .pair (fun σ y => fderiv ℂ (F σ) y v.2)
  | _+1,.step F S H,h => .step (Response.sense L bg v F) S fun t =>
    if t ∈ S.set then L.speedBranch bg v h (H t) (differentiatedTree (H t) ((Nat.le_succ _).trans h)) t else 0

variable {D E : Tree n Y (q+1)} {h : q+1 ≤ n+1}

omit [IsScalarTower ℝ ℂ Y] in
@[simp] theorem differentiatedTree_root (h : q+1 ≤ n+1) (D : Tree n Y (q+1)) :
    (L.differentiatedTree bg v D h).root = Response.sense L bg v D.root := by cases D; rfl

omit [IsScalarTower ℝ ℂ Y] in
@[simp] theorem differentiatedTree_support (h : q+1 ≤ n+1) (D : Tree n Y (q+1)) :
    (L.differentiatedTree bg v D h).support = D.support := by cases D; rfl

omit [IsScalarTower ℝ ℂ Y] in
theorem differentiatedTree_next (h : q+1 ≤ n+1) (D : Tree n Y (q+1)) (t : ℝ) :
    (L.differentiatedTree bg v D h).next t =
      if t ∈ D.support.set then L.speedBranch bg v h (D.next t) (L.differentiatedTree bg v (D.next t) ((Nat.le_succ _).trans h)) t
      else 0 := by cases D; rfl

omit [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] in
lemma velocityFactor_built (h : q+1 ≤ n+1) (hg : ∀ i,L.dep i → AnalyticOnNhd ℂ (bg i) J) (t : ℝ) :
    BuiltAtoms ((Nat.le_succ _).trans h) J (L.velocityFactor bg v h t) :=
  .product (.scalar ..) (L.velocityTree_built bg v _ hg _)

omit [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] in
lemma speedBranch_read (h : q+1 ≤ n+1) (D D' : Tree n Y q) (t : ℝ) {w : Point n Y} (hw : L.Balanced bg w) :
    (L.speedBranch bg v h D D' t).root w = D'.root w + (-(t:ℂ) * L.flow bg v (top h) w) * D.root w := by
  unfold speedBranch
  split
  · rename_i ht; simp [ht]
  rw [Tree.plus_root,Tree.product_root,velocityFactor,Tree.product_root,Pi.add_apply,Pi.mul_apply,Pi.mul_apply,
    scalarAtom_read,L.velocityTree_read bg v ((Nat.le_succ q).trans h) (top h) le_rfl hw]

omit [IsScalarTower ℝ ℂ Y] in
theorem differentiatedTree_legal {D : Tree n Y q} (h : q ≤ n+1)
    (hg : ∀ i,L.dep i → AnalyticOnNhd ℂ (bg i) J) (hD : D.Legal J) : (L.differentiatedTree bg v D h).Legal J := by
  induction D with
  | pair F => exact fun σ x hx => ((ContinuousLinearMap.apply ℂ ℂ v.2).analyticAt _).comp (hD σ x hx).fderiv
  | step F S H ih =>
    refine ⟨fun t ht => ite_eq_right ht,fun t => ?_⟩
    change Tree.Legal J (if t ∈ S.set then _ else 0)
    split
    · have hA := ih t ((Nat.le_succ _).trans h) (hD.2 t)
      have hB := (L.velocityFactor_built bg v h hg t).legal.product (hD.2 t)
      unfold speedBranch
      split
      · exact hA
      exact Tree.legal_sum _ (by intro i _;cases i <;> assumption)
    exact Tree.legal_zero _

omit [IsScalarTower ℝ ℂ Y] in
theorem differentiatedTree_clean {D : Tree n Y q} (h : q ≤ n+1) (hD : D.Clean) :
    (L.differentiatedTree bg v D h).Clean := by
  induction D with
  | pair F =>
    change F false = F true at hD
    change (fun x => fderiv ℂ (F false) x v.2) = (fun x => fderiv ℂ (F true) x v.2)
    rw [hD]
  | step F S H ih =>
    refine ⟨hD.1,?_⟩
    rw [differentiatedTree_next]
    split
    · rw [speedBranch,ite_eq_left rfl]
      exact ih 0 _ hD.2
    exact Tree.clean_zero

end Hilbert16.Flags.Layout

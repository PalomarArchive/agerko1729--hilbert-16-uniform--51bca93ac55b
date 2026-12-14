module

public import Hilbert16.Flags.Differentiate.Tree
public import Hilbert16.Flags.Segment.Regular

@[expose] public section

/-! The weighted derivative uses the regenerated velocity. A
real direction in the first free coordinate never changes the
terminal determination on the real sampling line. -/

noncomputable section
open Set Filter Function Topology Complex
open scoped Classical
namespace Hilbert16.Flags.Layout
open Transfer Generated
variable {α Y : Type} {l : Filter α} {f : Frame α} {n q : ℕ}
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ) (v : Point n Y) {J : Set Y}
open Response
variable {w : Point n Y}

omit [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y] in
lemma sense_sign (hv : (v.1 0).im = 0) (w : Point n Y) (t : ℝ) :
    Tree.sign (Response.line L bg v w t) = Tree.sign w := by
  have hd : ¬ L.dep 0 := fun h => (Fin.zero_le _).not_gt (L.child_lt h)
  simp [Tree.sign,Response.line,rebuild,L.regenerated_free bg hd,hv]

theorem differentiatedTree_read (h : q ≤ n+1) (hv : (v.1 0).im = 0)
    {D : Tree n Y q} (hD : D.Legal J) (hw : w.2 ∈ J) :
    (L.differentiatedTree bg v D h).root w = sense L bg v D.root w := by
  cases D with
  | step F S H => rfl
  | pair F =>
    have he : (Tree.pair F).root ∘ Response.line L bg v w = fun t : ℝ => F (Tree.sign w) (w.2+t • v.2) := by
      funext t
      simp only [comp_apply,Tree.root,sense_sign L bg v hv];rfl
    change _ = deriv ((Tree.pair F).root ∘ Response.line L bg v w) 0
    rw [he]
    have hh := ((hD (Tree.sign w) w.2 hw).differentiableAt.hasFDerivAt.restrictScalars ℝ)
    have ht : HasDerivAt (fun t : ℝ => w.2 + t • v.2) v.2 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const v.2).const_add w.2
    exact (hh.comp_hasDerivAt_of_eq 0 ht (by simp)).deriv.symm

theorem differentiatedTree_piece {D : Tree n Y (q+1)} (h : q+1 ≤ n+1) (hv : (v.1 0).im = 0)
    (hD : D.Legal J) (hw : w.2 ∈ J) (hb : L.Balanced bg w) (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) w.2)
    {t : ℝ} (ht : t ∈ D.support.set) (hd : DifferentiableAt ℝ ((D.next t).root ∘ Response.line L bg v w) 0) :
    sidePiece (top h) (L.differentiatedTree bg v D h) t w = sense L bg v (sidePiece (top h) D t) w := by
  let i := top h
  let A := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (n+1) => ℂ) i).comp
    (ContinuousLinearMap.fst ℝ (Fin (n+1) → ℂ) Y)
  have hu : HasDerivAt (coord i ∘ Response.line L bg v w) (L.flow bg v i w) 0 :=
    A.hasFDerivAt.comp_hasDerivAt 0 (line_derivative L bg v w hb hg)
  have hx := ((hu.const_mul ((-t:ℝ):ℂ)).cexp.mul hd.hasDerivAt).deriv
  simp only [comp_apply,line_zero L bg v w hb] at hx
  have hy : sense L bg v (sidePiece i D t) w =
      (Complex.exp (((-t:ℝ):ℂ)*coord i w) * (((-t:ℝ):ℂ)*L.flow bg v i w)) * (D.next t).root w +
        Complex.exp (((-t:ℝ):ℂ)*coord i w) * sense L bg v (D.next t).root w := hx
  rw [hy,sidePiece,Pi.mul_apply,L.differentiatedTree_next,ite_eq_left ht,speedBranch_read _ _ _ _ _ _ _ hb,
    differentiatedTree_read _ _ _ _ hv (hD.unroll.2 t) hw]
  simp only [Expansion.weight,Complex.ofReal_neg,i]
  ring

end Hilbert16.Flags.Layout

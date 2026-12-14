module

public import Hilbert16.Flags.RegularDerivative
public import Hilbert16.Elimination.RegularField

@[expose] public section

/-! Independent ordinary jets of normalized regular expressions. -/

noncomputable section
open Filter Function Set Topology
namespace Hilbert16.Elimination.Scales
variable {B : Box} {n : ℕ} {D : Scales B n} {F : B.Scalar}

def jet (F : B.Scalar) (k : ℕ) (v : B.Y) (q : B.X × B.Y) :=
  axial (fun y => F (q.1,y)) k v q.2

theorem Regular.jet (hf : D.Regular F) (hd : D.Differential) (k : ℕ) (v : B.Y) :
    D.Regular (jet F k v) := by
  induction k with
  | zero =>
    exact hf.congr (.of_forall fun _ => by simp [Scales.jet])
  | succ k ih =>
    have he := ih.derivatives hd
    refine (he.regular (0,v)).congr ?_
    filter_upwards [hf.analytic hd.analytic,he.analytic] with q hq ha
    have hx : AnalyticAt ℝ (fun y => F (q.1,y)) q.2 := hq.comp (analyticAt_const.prod analyticAt_id)
    have hu : HasDerivAt (fun t : ℝ => (q.1,q.2 + t • v)) (0,v) 0 := by
      have he : (fun t : ℝ => (q.1,q.2 + t • v)) = fun t => q + t • (0,v) := by
        ext <;> simp
      rw [he]
      simpa using (((hasDerivAt_id (0:ℝ)).smul_const ((0,v) : B.X × B.Y)).const_add q)
    exact (ha.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hu (by simp)).unique
      (axial_deriv hx k v)

theorem Regular.differentiated (hf : D.Regular F) (hd : D.Differential) : D.Differentiated F where
  analytic := (hf.analytic hd.analytic).filter_mono B.ranges_le_nearby
  derivative _ hg k v :=
    ((hf.jet hd k v).sub (D.regular_ordinary (axial_analytic hg k v))).asymptotic hd.analytic

/-- The normalized equation remains in the same regular algebra,
and all ordinary jets tend to those of the leading germ. -/
theorem Regular.normalized (hf : D.Regular F) (hd : D.Differential) :
    B.Identical F ∨ ∃ H : D.First F, D.Regular (D.normalize H.order F) ∧
      B.Limits (D.normalize H.order F) H.coeff := by
  rcases hf.order hd.analytic with he | ⟨⟨H⟩⟩
  · exact Or.inl (Box.identical_of_nearby he)
  have hr := hf.normalize H.order
  exact Or.inr ⟨H,hr,(hr.differentiated hd).limits H.analytic H.limit⟩

end Hilbert16.Elimination.Scales

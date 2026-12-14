module

public import Hilbert16.Interior.SceneTest

@[expose] public section

/-! # Small action at a nonconstant, bounded limiting gain -/

noncomputable section
open Set Filter Topology
namespace Hilbert16.Interior
open Dulac
variable {Q P : Type} {n : ℕ}

theorem Box.charge_gain (B : Box Q n) (hr : 0 < B.r) (q : Box.Params Q n)
    {s t : ℝ} (ht : s ≤ t) :
    |B.amount q (s,t)| * charge B.r (t-s) = |B.gain q t-B.gain q s|/B.r := by
  have hc : 0 ≤ charge B.r (t-s) := by
    simpa [charge] using charge_mono B.r hr.le (sub_nonneg.mpr ht)
  have ha : |rate B.start B.r| = B.r := by
    cases B.start <;> simp [rate,abs_of_pos hr]
  have he : B.amount q (s,t)*charge B.r (t-s) = (B.gain q t-B.gain q s)/rate B.start B.r := by
    unfold Box.amount Box.gain
    rw [mul_assoc,← primitive_sub]
    simp only [primitive,ite_eq_right hr.ne']
    ring
  simpa only [abs_mul,abs_div,abs_of_nonneg hc,ha] using congrArg abs he

variable [NormedAddCommGroup P] [NormedSpace ℝ P] (D : Frame P)
namespace Frame

def ignore : Frame (P × Plane) where
  region := D.region.pull current analytic_current
  t w := D.t (current w)
  z w := D.z (current w)
  analytic_t w h := (D.analytic_t _ h).comp (analytic_current w)
  analytic_z w h := (D.analytic_z _ h).comp (analytic_current w)

variable {D}
theorem Regular.ignore {p : P} {V : Plane → Plane} {S : Set Plane}
    (h : D.Regular p V S) (x : Plane) : D.ignore.Regular (p,x) V S :=
  ⟨h.open_U,fun y hy => h.sub y hy,h.av,h.inc,h.transverse⟩

end Frame

variable {D}
theorem Bridge.Framed.ignore [FiniteDimensional ℝ P] (h : Bridge.Framed D) : Bridge.Framed D.ignore := by
  have k (U : Set ((P × Plane) × Plane)) : Formula U Frame.current := Code.first.fst.pair Code.second
  exact ⟨h.region.pull (ha := Frame.analytic_current) (k _),h.t.comp (k _) (fun _ hx => hx),
    h.z.comp (k _) (fun _ hx => hx)⟩

end Hilbert16.Interior

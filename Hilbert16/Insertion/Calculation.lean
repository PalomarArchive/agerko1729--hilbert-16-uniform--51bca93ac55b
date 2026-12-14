module

public import Hilbert16.Insertion.Calculated

@[expose] public section

/-! Composition and a change of visible floor for recorded formulas. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Calculated
open Elimination Flags
variable {D : Chart} {L U : HitFloor} {S P : Set D.Scalar} {f : D.Scalar} (h : Calculated D L S f)
include h

theorem substitute (hi : ∀ u ∈ S, Calculated D U P u)
    (ht : ∀ g, Divisor D L g → Divisor D U g) : Calculated D U P f := by
  induction h with
  | input hu => exact hi _ hu
  | constant _ => exact constant _
  | ordinary _ => exact ordinary _
  | weight a ha => exact weight a ha
  | add _ _ ih ik => exact ih.add ik
  | neg _ ih => exact ih.neg
  | mul _ _ ih ik => exact ih.mul ik
  | inv _ k ih => exact ih.inv (ht _ k)
  | diff _ v ih => exact ih.diff v
  | germ _ he ih => exact ih.germ he

theorem transfer (hv : U.Visible L.r) : Calculated D U S f :=
  h.substitute (fun _ h => input h) (fun _ k => ⟨k.joint,k.visible.transfer hv,k.nonzero⟩)

theorem compose (hi : ∀ u ∈ S, Calculated D L P u) : Calculated D L P f :=
  h.substitute hi (fun _ k => k)

theorem full (ha : ∀ᶠ z in D.box.nearby, AnalyticAt ℝ f z) : f ∈ (ring D L S).full := by
  intro k
  induction k generalizing f with
  | zero => exact ⟨h,ha⟩
  | succ _ ih => exact ⟨ih h ha,fun v => ih (h.diff v) (ha.mono fun _ hu => Scales.analytic_diff hu _)⟩

theorem jet (ha : ∀ᶠ z in D.box.ranges, AnalyticAt ℝ f z) (j : ℕ) (v : D.box.Y) :
    Calculated D L S (Scales.jet f j v) :=
  (Box.GermRing.jet (h.full (eventually_bind.mpr (ha.mono fun _ k => k.eventually_analyticAt))) j v 0).1

theorem normalize {a : Exponent D.n} (ha : 0 ≤ a) (hv : L.Visible (D.values (D.W.monomial a))) :
    Calculated D L S (D.W.normalize a f) := by
  rw [Scales.normalize,div_eq_mul_inv]
  exact h.mul ((weight a ha).inv (Divisor.weight a hv))

theorem pow (n : ℕ) : Calculated D L S (f^n) := (ring D L S).ring.pow_mem h n

theorem pivot {A : D.box.Axis} {m : ℕ} (C : A.Contacts f m) (ha : ∀ᶠ z in D.box.ranges, AnalyticAt ℝ f z) :
    Calculated D L S (Insertion.pivot C) := h.jet ha (m-1) _

theorem mass {A : D.box.Axis} {m : ℕ} (C : A.Contacts f m) (ha : ∀ᶠ z in D.box.ranges, AnalyticAt ℝ f z) :
    Calculated D L S (GraphRules.preMass C) :=
  (ring D L S).ring.sum_mem fun j _ => (h.jet ha j A.dir).pow (power m j)

end Hilbert16.Insertion.Calculated

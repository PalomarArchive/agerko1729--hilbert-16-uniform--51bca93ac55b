module

public import Hilbert16.Insertion.ClearedDiff
public import Hilbert16.Flags.JetOperation

@[expose] public section

/-! Rational representatives of every mixed derivative, including the
ordinary directional jets in the coefficient mass. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Cleared
open Elimination Box Scales
variable {X : Type} {R : Subring (X → ℝ)} {D : Chart} {L : HitFloor} {p : D.box.X × D.box.Y → X}
  {f : D.Scalar}

structure Model (R : Subring (X → ℝ)) (D : Chart) (L : HitFloor) (p : D.box.X × D.box.Y → X) : Prop where
  constants : ∀ c, (fun _ => c) ∈ R
  analytic : ∀ u ∈ R, ∀ᶠ z in D.box.nearby, AnalyticAt ℝ (u ∘ p) z
  fields : ∀ v u, u ∈ R → Cleared R L p (diff (u ∘ p) v)

namespace Model
variable (h : Model R D L p)

def germs : D.box.GermRing where
  ring := ring R L p
  germ := congr
  constants c := from_base (h.constants c)

include h

theorem smooth (hf : Cleared R L p f) : ∀ᶠ z in D.box.nearby, AnalyticAt ℝ f z := by
  obtain ⟨u,hu,w,hw,hd,he⟩ := hf
  apply eventually_bind.mpr
  filter_upwards [(h.analytic u hu).filter_mono D.box.ranges_le_nearby,
    (h.analytic w hw).filter_mono D.box.ranges_le_nearby,hd.nonzero.filter_mono D.box.ranges_le_nearby,
    eventually_bind.mp he] with z hu hw hn he
  change f =ᶠ[𝓝 z] (u ∘ p)/(w ∘ p) at he
  exact ((hu.div hw hn).congr he.symm).eventually_analyticAt

theorem diff (hf : Cleared R L p f) (v) : Cleared R L p (Scales.diff f v) :=
  hf.derivative v (fun u hu => (h.analytic u hu).mono fun _ hs => hs.differentiableAt) (h.fields v)

theorem full (hf : Cleared R L p f) : f ∈ h.germs.full := by
  intro k
  induction k generalizing f with
  | zero => exact ⟨hf,h.smooth hf⟩
  | succ _ ih => exact ⟨ih hf,fun v => ih (h.diff hf v)⟩

theorem jet (hf : Cleared R L p f) (k : ℕ) (v : D.box.Y) :
    Cleared R L p (Scales.jet f k v) := (GermRing.jet (h.full hf) k v 0).1

theorem mass (hf : Cleared R L p f) {A : D.box.Axis} {m} (C : A.Contacts f m) :
    Cleared R L p (GraphRules.preMass C) :=
  (ring R L p).sum_mem fun j _ => (ring R L p).pow_mem (h.jet hf j A.dir) (power m j)

end Model
end Hilbert16.Insertion.Cleared

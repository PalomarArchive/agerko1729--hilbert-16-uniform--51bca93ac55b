module

public import Hilbert16.Insertion.Certificate.Derivative
public import Hilbert16.Insertion.ClearedRoot

@[expose] public section

/-! # Certificates through differential operations and graph pullback -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Certified
open Elimination Box Scales
variable {K : GraphRules} {X : Type} {R : Subring (X → ℝ)} {D : Chart} {L : HitFloor} {p : D.box.X × D.box.Y → X}
  {f : D.Scalar}

structure Model (K : GraphRules) (R : Subring (X → ℝ)) (D : Chart) (L : HitFloor) (p : D.box.X × D.box.Y → X) : Prop where
  constants : ∀ c, (fun _ => c) ∈ R
  analytic : ∀ u ∈ R, ∀ᶠ z in D.box.nearby, AnalyticAt ℝ (u ∘ p) z
  fields : ∀ v u, u ∈ R → Certified K R L p (diff (u ∘ p) v)

namespace Model
variable (h : Model K R D L p)

def germs : D.box.GermRing where
  ring := ring K R L p
  germ := congr
  constants c := from_base (h.constants c)

include h

theorem cleared : Cleared.Model R D L p :=
  ⟨h.constants,h.analytic,fun v _ hu => (h.fields v _ hu).cleared⟩

theorem smooth (hf : Certified K R L p f) : ∀ᶠ z in D.box.nearby, AnalyticAt ℝ f z :=
  h.cleared.smooth hf.cleared

theorem diff (hf : Certified K R L p f) (v) : Certified K R L p (Scales.diff f v) :=
  hf.derivative v (fun u hu => (h.analytic u hu).mono fun _ hs => hs.differentiableAt) (h.fields v)

theorem full (hf : Certified K R L p f) : f ∈ h.germs.full := by
  intro k
  induction k generalizing f with
  | zero => exact ⟨hf,h.smooth hf⟩
  | succ _ ih => exact ⟨ih hf,fun v => ih (h.diff hf v)⟩

theorem jet (hf : Certified K R L p f) (k : ℕ) (v : D.box.Y) :
    Certified K R L p (Scales.jet f k v) := (GermRing.jet (h.full hf) k v 0).1

theorem mass (hf : Certified K R L p f) {A : D.box.Axis} {m} (C : A.Contacts f m) :
    Certified K R L p (GraphRules.preMass C) :=
  (ring K R L p).sum_mem fun j _ => (ring K R L p).pow_mem (h.jet hf j A.dir) (power m j)

end Model

theorem pull {E : Chart} {U : HitFloor} {g : E.box.X × E.box.Y → D.box.X × D.box.Y}
    (hf : Certified K R L p f) (ht : Tendsto g E.box.nearby D.box.nearby)
    (hd : Cleared.Preserves R D E L U p g)
    (hk : ∀ f ∈ K.algebra D, f ∘ g ∈ K.algebra E) : Certified K R U (p ∘ g) (f ∘ g) := by
  obtain ⟨u,hu,w,hw,hb,hW,he⟩ := hf
  exact ⟨u,hu,w,hw,hd w hw hb,hk _ hW,ht.eventually he⟩

end Hilbert16.Insertion.Certified


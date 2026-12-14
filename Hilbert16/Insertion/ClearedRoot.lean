module

public import Hilbert16.Insertion.ClearedRing

@[expose] public section

/-! Restrict a differential presentation through a regular implicit
equation. The sole additional divisor is its nonvanishing Jacobian. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Cleared
open Elimination Box
variable {X : Type} {R : Subring (X → ℝ)} {D E : Chart} {L U : HitFloor}
  {p : D.box.X × D.box.Y → X} {g : E.box.X × E.box.Y → D.box.X × D.box.Y} {f : D.Scalar}

def Preserves (R : Subring (X → ℝ)) (D E : Chart) (L U : HitFloor)
    (p : D.box.X × D.box.Y → X) (g : E.box.X × E.box.Y → D.box.X × D.box.Y) :=
  ∀ w ∈ R, Divisor D L (w ∘ p) → Divisor E U (w ∘ p ∘ g)

theorem pull (hf : Cleared R L p f) (ht : Tendsto g E.box.nearby D.box.nearby)
    (hd : Preserves R D E L U p g) : Cleared R U (p ∘ g) (f ∘ g) := by
  obtain ⟨u,hu,w,hw,hb,he⟩ := hf
  exact ⟨u,hu,w,hw,hd w hw hb,ht.eventually he⟩

theorem Model.root {A : D.box.Axis} {t : A.rest.Scalar} {n : ℕ} (W : Scales A.rest n)
    (h : Model R D L p) (hf : Cleared R L p f) (hu : A.RootGraph f t)
    (hd : Preserves R D ⟨A.rest,n,W⟩ L U p (A.plan t)) :
    Model R ⟨A.rest,n,W⟩ U (p ∘ A.plan t) := by
  let E : Chart := ⟨A.rest,n,W⟩
  have ha := (h.smooth hf).filter_mono D.box.ranges_le_nearby
  obtain ⟨c,hc,ht⟩ := hu.derivative_limit ha
  let J := Scales.diff f (0,A.dir)
  have hs := stable_of_limit (ht.mono_left D.box.ranges_le_nearby) hc
  have hi : Cleared R L p J⁻¹ :=
    (h.diff hf _).inv ⟨JointFactor.of_limit hc (ht.mono_left D.box.ranges_le_nearby),hs.visible L,ht.eventually_ne hc⟩
  have hp {u : D.Scalar} (he : Cleared R L p u) :
      Cleared (D := E) R U (p ∘ A.plan t) (u ∘ A.plan t) := he.pull hu.nearby hd
  refine ⟨h.constants,?_,?_⟩
  · intro u hx
    filter_upwards [hu.near_analytic,hu.nearby.eventually (h.analytic u hx)] with z hc hz
    exact hz.comp ((A.analytic _).comp (analyticAt_id.prod hc))
  intro v u hx
  have hv := (hp ((h.diff hf (A.flat v)).neg.mul hi)).congr (hu.derivative ha v).symm
  have h₁ := hp (h.fields (A.flat v) u hx)
  have h₂ := hp (h.fields (0,A.dir) u hx)
  refine (h₁.add (hv.mul h₂)).congr ?_
  filter_upwards [hu.near_analytic,hu.nearby.eventually (h.analytic u hx)] with z hc hz
  exact (Axis.diff_plan hc.differentiableAt hz.differentiableAt v).symm

end Hilbert16.Insertion.Cleared

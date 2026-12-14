module

public import Hilbert16.Interior.Confinement

@[expose] public section

/-!
# Annular transfers centred at the entry endpoint

The scalar coordinate and the coefficients may depend
on the entry point. Freezing that point during a passage
and then pulling the analytic system back to its graph
preserves the derivative along an output transversal.
-/

namespace Hilbert16.Interior

open Dulac Filter Set Function Assembly
open scoped Topology

noncomputable section

variable {P Q Z : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def anchor (w : P × Ends) := ((w.1,w.2.1),w.2)

theorem analytic_anchor (w : P × Ends) : AnalyticAt ℝ anchor w :=
  (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)).prod analyticAt_snd

def Graph.anchored (G : Graph (P × Plane) Z Q) : Graph P Z Q where
  field := G.field
  dom := G.dom
  solves := G.solves
  base := G.base.pull anchor analytic_anchor
  value := G.value ∘ anchor
  read := G.read
  out := G.out ∘ anchor
  analytic_value w h := (G.analytic_value _ h).comp (analytic_anchor w)
  analytic_out w h := (G.analytic_out _ h).comp (analytic_anchor w)

variable {p : P} {x y : Plane}

theorem derivative_anchored {f : (P × Plane) × Ends → Q} (ha : AnalyticAt ℝ f ((p,x),x,y)) (v : Plane) :
    fderiv ℝ (fun e : Ends => f ((p,e.1),e)) (x,y) (0,v) =
      fderiv ℝ (fun e : Ends => f ((p,x),e)) (x,y) (0,v) := by
  have h := ha.differentiableAt.hasFDerivAt
  have hi := hasFDerivAt_id (𝕜 := ℝ) (x,y)
  have hu := ((hasFDerivAt_const (𝕜 := ℝ) p (x,y)).prodMk hi.fst).prodMk hi
  have hv := (hasFDerivAt_const (𝕜 := ℝ) (p,x) (x,y)).prodMk hi
  have h₁ := (h.comp (f := fun e : Ends => ((p,e.1),e)) (x,y) hu).fderiv
  have h₂ := (h.comp (x,y) hv).fderiv
  change fderiv ℝ (fun e : Ends => f ((p,e.1),e)) (x,y) = _ at h₁
  change fderiv ℝ (fun e : Ends => f ((p,x),e)) (x,y) = _ at h₂
  rw [h₁,h₂]
  rfl

namespace Frame.Transfer

variable {D : Frame (P × Plane)} (A : D.Transfer Q) (S : Slots Q Z)
  {V : Plane → Plane} {U : Set Plane}

def Matches (p : P) (V : Plane → Plane) (U : Set Plane) : Prop :=
  ∀ x y, Surface.Runs V U x y → D.args A.coeff ((p,x),x,y) ∈ A.dom.U →
    endpoint A.F (D.args A.coeff ((p,x),x,y)) = D.state (p,x) y

theorem anchored [CompleteSpace Q] (hr : Surface.Runs V U x y) (h : D.Regular (p,x) V U)
    (he : A.Matches p V U) (ha : D.args A.coeff ((p,x),x,y) ∈ A.dom.U) :
    ∃ z, Nonempty (Physical (A.graph S).anchored.rule p V (x,y) z) := by
  let G := A.graph S
  have hh : G.admissible (p,x) (x,y) := ⟨h.base hr,by rwa [A.arg_eq]⟩
  obtain ⟨v,hv,hu⟩ := A.transverse S h hr
  have hd : AnalyticAt ℝ (fun w => G.read (G.value w)) ((p,x),x,y) :=
    (G.read.analyticAt _).comp (G.analytic_value _ hh.1)
  refine ⟨_,G.anchored.physical_of_match hh (0,v) ((derivative_anchored hd v).trans hv)
    (fun h' => hu ((derivative_anchored (G.analytic_out _ hh.1) v).symm.trans h')) h.open_U hr ?_⟩
  apply Eventually.of_forall
  rintro ⟨u,v⟩ hh hrun
  have hv : G.arg (p,u) (u,v) ∈ A.dom.U := hh.2
  change endpoint A.F (G.arg (p,u) (u,v)) - D.state (p,u) v = 0
  rw [A.arg_eq] at hv ⊢
  exact sub_eq_zero.mpr (he _ _ hrun hv)

end Frame.Transfer
end
end Hilbert16.Interior

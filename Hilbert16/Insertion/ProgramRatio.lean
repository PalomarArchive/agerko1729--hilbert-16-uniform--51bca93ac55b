module

public import Hilbert16.Insertion.ProgramLift

@[expose] public section

/-! Program for a bounded residual at an active monomial width. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Parameter.Solution
open Elimination Box Flags
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {a : Exponent (D.n+1)} {A : B.Axis} {F : B.Scalar} {m : ℕ} {C : A.Contacts F m}
  {P : Parameter} (V : P.Solution G a C) {K : GraphRules} (U : K.Parameters)
  (hg : K.good G) (hh : K.good V.H) (ht : K.Section (P.graph G) V.H V.Z)
  {L : HitFloor}
include U ht

theorem program (S : Set B.Scalar) (hf : Calculated G.chart L S (pivot C)) :
    Program K (Vertex.of hg) L S (Vertex.of hh) (pulled S V.project) P.σ V.project := by
  let T := insert (pivot C) S
  let Q := pulled T (P.old B)
  let R := L.pull P.inc.tendsto_atTop
  have hp := (U G hg P).1
  have h₀ : Calculated (P.graph G).chart R Q (pivot C ∘ P.old B) :=
    .input ⟨pivot C,Or.inl rfl,rfl⟩
  have hw : Calculated (P.graph G).chart R Q (P.scale G a) := by
    rw [P.scale_eq]
    exact Calculated.weight (D := (P.graph G).chart) a V.pos.le
  have hx : Calculated (P.graph G).chart R Q (P.value B) :=
    Calculated.ordinary (D := (P.graph G).chart) (ContinuousLinearMap.snd ℝ B.Y ℝ)
  have he : Calculated (P.graph G).chart R Q (P.target G a (pivot C)) :=
    (Calculated.ring _ _ _).ring.sub_mem h₀ (hw.mul hx)
  have h₁ := Program.param (Vertex.of hg) L T P hp
  have h₂ := Program.root (Vertex.of hp) R Q he ht.solves (ZeroGraph.anchor V.Z V.eqn) hh V.agrees ht.pull
  have h₃ := Program.append P.inc h₁ h₂
  refine (h₃.restrict (V := pulled S V.project) ?_).before ?_
  · rintro f ⟨u,hu,rfl⟩
    exact ⟨u ∘ P.old B,⟨u,Or.inr hu,rfl⟩,rfl⟩
  rintro f (rfl|hu)
  · exact hf
  exact .input hu

set_option maxHeartbeats 700000 in
theorem program_rescale (hf : F ∈ K.algebra G.chart)
    (hw : (L.pull P.inc.tendsto_atTop).Visible (V.H.chart.values V.width)) :
    Program K (Vertex.of hg) L {F} (Vertex.of hh) {V.calibrated.field} P.σ V.calibrated.project := by
  have hs : Calculated G.chart L {F} F := .input rfl
  have pr := V.program U hg hh ht {F} (hs.pivot (A := A) C (K.analytic G hg hf))
  let R := L.pull P.inc.tendsto_atTop
  let Q := pulled {F} V.project
  have hd : Divisor V.H.chart R V.width := ⟨(JointFactor.weight (D := V.H.chart) a).congr
    ((V.mono a).filter_mono (P.axis A).rest.ranges_le_nearby),hw,Eventually.of_forall fun _ => (V.positive _).ne'⟩
  have hv : Calculated V.H.chart R Q V.width := (Calculated.weight (D := V.H.chart) a V.pos.le).germ (V.mono a)
  have ha : Calculated V.H.chart R Q (F ∘ V.project) := .input ⟨F,rfl,rfl⟩
  have he := (ha.germ (V.germ.symm.fun_comp F)).mul ((hv.inv hd).pow m)
  have hk : Calculated V.H.chart R Q V.calibrated.field := he.germ (Eventually.of_forall fun z => by
    change F (V.calibrated.project z) * (V.width z)⁻¹^m = F (V.calibrated.project z) / V.width z^m
    rw [inv_pow,div_eq_mul_inv])
  exact (pr.after P.inc (Y := Vertex.of hh) (V := ({V.calibrated.field} : Set (P.axis A).rest.Scalar)) (by rintro _ rfl; exact hk)).germ V.germ.symm

end Hilbert16.Insertion.Parameter.Solution

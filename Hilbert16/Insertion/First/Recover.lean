module

public import Hilbert16.Insertion.First.Cursor

@[expose] public section

/-! Inverse bounds after the final implicit solves. Each
control is either a retained input or a normalized equation. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) {α : Type} {D : System α}
    (W : Workspace C.lower D) (c : W.slots.V × W.P) (σ : ℕ → ℕ)
    (hs : StrictMono σ) (x : ℕ → (C.upper W).Inputs)


namespace Start
variable {C W c σ hs x} (P : C.Start W c σ hs x)


namespace Return
variable {P} (S : P.Return)

variable {V H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    {u : ℕ → H} (T : AddParams S.Y.graph S.Y.good u)

variable {L N : HitFloor} {U : S.Y.fields} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {b : (C.upper W).Inputs → E}

omit [FiniteDimensional ℝ V] in
theorem final_inverse (Q : S.setup.Cursor V)
    (pr : Program K S.Y L U Q.Z (pulled U Q.forward) id Q.forward)
    (hv : L.Visible (S.width ∘ S.Y.box.atHit)) (hw : L.Visible (N.r ∘ S.index))
    (hb : Core ((C.upper W).ranges c) b)
    (hc : Controls N (fun i => (C.upper W).original.prod (fderiv ℝ b (x i)))
      (fun _ => ContinuousLinearMap.id ℝ _))
    (hz : b ∘ S.p ∘ Q.forward =ᶠ[Q.Z.box.nearby] 0) :
    Controls L (fderiv ℝ (S.outputMap Q.forward) ∘ Q.Z.box.atHit) (fun _ => ContinuousLinearMap.id ℝ _) := by
  apply Q.inverse pr
  exact S.replay_control tendsto_id (ContinuousLinearMap.id ℝ E) pr.reads.hits
    ((Q.Z.box.hits.eventually pr.path.choose.smooth).mono fun _ hi => hi.differentiableAt)
    (hv.congr (S.output_hit pr).symm) hw hb hc (Q.Z.box.hits.eventually (eventually_bind.mp hz))

variable (r : RowSplit E) {u : ℕ → r.Extra} (T : AddParams S.Y.graph S.Y.good u)
    (Q : (S.added T).Cursor V)

abbrev widened := T.old ∘ Q.forward
abbrev widenedFree := (Q.first.trans T.free).toContinuousLinearMap

omit [FiniteDimensional ℝ V] in
theorem widened_free (z) : (S.widened r T Q z).1 = S.widenedFree r T Q z.1 := by
  change (T.old (Q.forward z)).1 = _
  rw [T.exact_old,Q.linear]
  rfl

omit [FiniteDimensional ℝ V] in
theorem widened_program {R : (Vertex.of T.good).fields}
    (hp : Program K S.Y L U (Vertex.of T.good) R id T.old)
    (hq : Program K (Vertex.of T.good) L R Q.Z (pulled R Q.forward) id Q.forward)
    (he : pulled U T.old ⊆ R) : Program K S.Y L U Q.Z (pulled U (S.widened r T Q)) id (S.widened r T Q) := by
  refine (hp.append strictMono_id hq).restrict ?_
  rintro _ ⟨f,hf,rfl⟩
  exact ⟨_,he ⟨_,hf,rfl⟩,rfl⟩

omit [FiniteDimensional ℝ V] in
theorem narrow_inverse [CompleteSpace E] {R : (Vertex.of T.good).fields}
    (pr : Program K (Vertex.of T.good) L R Q.Z (pulled R Q.forward) id Q.forward)
    (hv : L.Visible (S.width ∘ S.Y.box.atHit)) (hw : L.Visible (N.r ∘ S.index))
    (hb : Core ((C.upper W).ranges c) b)
    (hc : Controls N (fun i => (C.upper W).original.prod (r.keep.comp (fderiv ℝ b (x i))))
      (fun _ => ContinuousLinearMap.id ℝ _))
    (hz : r.keep ∘ b ∘ S.p ∘ T.old ∘ Q.forward =ᶠ[Q.Z.box.nearby] 0)
    (k : ℕ) (he : r.omitRow ∘ b ∘ S.p ∘ T.old ∘ Q.forward =ᶠ[Q.Z.box.nearby]
      fun z => S.width (T.old (Q.forward z)) ^ k • T.control (Q.forward z)) :
    Controls L (fderiv ℝ (S.outputMap (S.widened r T Q)) ∘ Q.Z.box.atHit)
      (fun _ => ContinuousLinearMap.id ℝ _) := by
  have ha : S.width ∘ T.old ∘ Q.forward ∘ Q.Z.box.atHit =ᶠ[atTop] S.width ∘ S.Y.box.atHit :=
    pr.reads.hits.mono fun _ hi => congrArg _ ((congrArg T.old hi).trans (T.hit _))
  apply Q.inverse pr
  exact S.narrow_control tendsto_id r T pr.reads.hits
    ((Q.Z.box.hits.eventually pr.path.choose.smooth).mono fun _ hi => hi.differentiableAt)
    (hv.congr ha.symm) hw hb hc (Q.Z.box.hits.eventually (eventually_bind.mp hz)) k
    (Q.Z.box.hits.eventually (eventually_bind.mp he))
end Return

end Start
end Hilbert16.Insertion.Vertex.Centre


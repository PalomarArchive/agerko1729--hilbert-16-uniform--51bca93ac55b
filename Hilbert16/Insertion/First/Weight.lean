module

public import Hilbert16.Insertion.First.Output

@[expose] public section

/-! All independent monomials in the enlarged workspace
are exact weights on the returned chart. -/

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

variable {Z : Vertex K} {U : S.Y.fields} {L : HitFloor} {q : Z.points → S.Y.points}
variable (e : Exponent (D.n+1))

abbrev mu (q : Z.points → S.Y.points) := (C.upper W).factor e ∘ S.p ∘ q

theorem factor_exact :
    ∃ b, (C.upper W).factor e ∘ S.p =ᶠ[S.Y.box.nearby] S.Y.chart.W.monomial b := by
  obtain ⟨M,hM⟩ := extends_floor S.floor S.inc
  have hf : Calculated P.top.chart M {P.residual} P.residual := .input rfl
  have hp := S.program hf hM
  obtain ⟨b,hb⟩ := hp.path.choose.exact_weight e
  rw [P.monomial] at hb
  exact ⟨b,hb⟩

theorem mu_exact (pr : Program K S.Y L U Z (pulled U q) id q) :
    ∃ b, S.mu e q =ᶠ[Z.box.nearby] Z.chart.W.monomial b := by
  obtain ⟨a,ha⟩ := S.factor_exact e
  obtain ⟨b,hb⟩ := pr.path.choose.exact_weight a
  exact ⟨b,(ha.comp_tendsto pr.reads.nearby).trans hb⟩

theorem mu_joint (pr : Program K S.Y L U Z (pulled U q) id q) :
    JointFactor Z.chart (S.mu e q) := by
  obtain ⟨b,hb⟩ := S.mu_exact e pr
  exact (JointFactor.weight b).congr (hb.symm.filter_mono Z.box.ranges_le_nearby)

theorem mu_signed (w : K.WidthRules) (pr : Program K S.Y L U Z (pulled U q) id q) :
    S.mu e q ∈ K.algebra Z.chart := by
  obtain ⟨b,hb⟩ := S.mu_exact e pr
  exact w.germ (K.weight Z.good b) hb.symm

theorem mu_hit (pr : Program K S.Y L U Z (pulled U q) id q) :
    Z.chart.values (S.mu e q) =ᶠ[atTop] (C.upper W).factor e ∘ x ∘ S.index :=
  (pr.reads.hits.and S.anchor).mono fun _ h => congrArg _ ((congrArg S.p h.1).trans h.2)

theorem mu_width (h : S.Bounded e) : S.mu e q = S.outputWidth q := by
  change _ = S.width ∘ q
  rw [S.direct_width h]
  rfl
end Return

end Start
end Hilbert16.Insertion.Vertex.Centre


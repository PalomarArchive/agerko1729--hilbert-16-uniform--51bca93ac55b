module

public import Hilbert16.Insertion.First.Replayed
public import Hilbert16.Insertion.First.Parameters

@[expose] public section

/-! Invert the replayed projection in the narrow case as
well. The extra equations recover the bounded controls. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion

variable {V E H : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {l : Filter V} {q : Filter E} {f : V → E} {g : E → H}

variable {W Z : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {ι : Type*} {r : Filter ι} {L : Floor r} {x : ι → V}
    {a : V → E} {b : E → H} {c : V → Z} {J : ι → V →L[ℝ] Z}

theorem Controls.affine_inverse {b : E →L[ℝ] V} {w : V} (h : Controls L J (fderiv ℝ a ∘ x))
    (ha : ∀ᶠ i in r, DifferentiableAt ℝ a (x i)) (he : ∀ᶠ i in r, b ∘ a =ᶠ[𝓝 (x i)] fun z => z+w) :
    Controls L J (fun _ => ContinuousLinearMap.id ℝ V) := by
  refine (h.linear b).congr .rfl ?_
  filter_upwards [ha,he] with i hi he
  exact ((b.hasFDerivAt.comp _ hi.hasFDerivAt).congr_of_eventuallyEq he.symm).unique ((hasFDerivAt_id _).add_const w)

end Hilbert16.Insertion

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

variable {V E H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ι : Type*} {l : Filter ι} {U : Floor l} {z : ι → V} {τ : ι → ℕ}
    (hτ : Tendsto τ l atTop) {g : V → S.Y.points} {b : (C.upper W).Inputs → E}
    (q : E →L[ℝ] H)

variable (r : RowSplit E) {u : ℕ → r.Extra} (T : AddParams S.Y.graph S.Y.good u)
    {p : V → T.box.X × T.box.Y}
include hτ

set_option maxHeartbeats 700000 in
theorem narrow_control [CompleteSpace E] {N : HitFloor}
    (hp : p ∘ z =ᶠ[l] T.box.atHit ∘ τ) (hg : ∀ᶠ i in l, DifferentiableAt ℝ p (z i))
    (hv : U.Visible (S.width ∘ T.old ∘ p ∘ z)) (hw : U.Visible (N.r ∘ S.index ∘ τ))
    (hb : Core ((C.upper W).ranges c) b)
    (hc : Controls N (fun i => (C.upper W).original.prod (r.keep.comp (fderiv ℝ b (x i))))
      (fun _ => ContinuousLinearMap.id ℝ _))
    (hz : ∀ᶠ i in l, r.keep ∘ b ∘ S.p ∘ T.old ∘ p =ᶠ[𝓝 (z i)] 0)
    (k : ℕ) (he : ∀ᶠ i in l, r.omitRow ∘ b ∘ S.p ∘ T.old ∘ p =ᶠ[𝓝 (z i)]
      fun t => S.width (T.old (p t)) ^ k • T.control (p t)) :
    Controls U (fderiv ℝ (S.original ∘ T.old ∘ p) ∘ z) (fderiv ℝ p ∘ z) := by
  have ht := (T.box.hits.comp hτ).congr' hp.symm
  have hi : T.old ∘ p ∘ z =ᶠ[l] S.Y.box.atHit ∘ τ :=
    (hp.fun_comp T.old).trans (.of_forall fun _ => T.hit _)
  have hd : ∀ᶠ i in l,DifferentiableAt ℝ (T.old ∘ p) (z i) :=
    hg.mono fun _ h => T.old.differentiableAt.comp _ h
  have hj := S.replay_control (g := T.old ∘ p) hτ r.keep hi hd hv hw hb hc hz
  have hr : Core S.Y.box.ranges (r.omitRow ∘ b ∘ S.p) := (S.presence.along S.arrives hb).map r.omitRow
  exact T.rescaled k ht hg S.roots.core hr hv he hj
end Return

end Start
end Hilbert16.Insertion.Vertex.Centre

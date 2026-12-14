module

public import Hilbert16.Insertion.First.Match
public import Hilbert16.Insertion.First.Recover
public import Hilbert16.Insertion.OrderedImage

@[expose] public section

/-! What the ordered replay retains after all lower
equations have been restored. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre.Placement
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    {C : X.Centre F A m} {B : Vertex K} {T : B.fields} {L : HitFloor}
    {v : View C.lower {C.C.H} B L T} {s : v.Surface} {t : C.Raised (input_goes v)}
    {r : Trials v s t} {σ τ : ℕ → ℕ} {hσ : StrictMono σ} {N : HitFloor}
    {n k : ℕ} (P : Placement r hσ τ N n k)
    (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
    (hτ : Tendsto τ atTop atTop) (hv : N.Visible (L.r ∘ τ)) (hu : v.Widths)

variable (S : P.start.Return) (e : Exponent (B.system.n+1))

abbrev budget := N.pull S.index_inc.tendsto_atTop
abbrev shadowHits := B.native ∘ B.box.atHit ∘ τ ∘ S.index

def Accurate := Tendsto (fun i => S.width (S.Y.box.atHit i) / N.r (S.index i)) atTop (𝓝 1)

structure Replay where
  Q : S.setup.Cursor B.box.Y
  ξ : ℕ → S.Y.points
  matched : S.setup.project ∘ ξ =ᶠ[atTop] v.W.trace v.states ∘ P.shadowHits S
  path : Program K S.Y (P.budget S) (P.outer_fields S) Q.Z (pulled (P.outer_fields S) Q.forward) id Q.forward
  zero : r.value n ∘ S.p ∘ Q.forward =ᶠ[Q.Z.box.nearby] 0
  jets : ∀ j ≤ m, ∀ k, ∃ b > 0, Implicit.Jets atTop (clock (P.budget S)) b
    (Q.shadow (P.shadowHits S) ξ) Q.Z.box.atHit k
    (C.oldCoefficient v.W e j ∘ S.setup.project ∘ Q.ref v.states)
    (fun z => C.C.coeff (v.W.original (S.rest (Q.forward z))) j / S.mu e Q.forward z^(m-j))

end Hilbert16.Insertion.Vertex.Centre.Placement

namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags Reexpansion

def Replays (K : GraphRules) : Prop :=
  ∀ {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ} {C : X.Centre F A m}
    {B : Vertex K} {T : B.fields} {L : HitFloor} {v : View C.lower {C.C.H} B L T} {s : v.Surface}
    {t : C.Raised (input_goes v)} (r : Trials v s t) {σ τ : ℕ → ℕ} (hσ : StrictMono σ) (N : HitFloor)
    {e : Exponent (B.system.n+1)} {M : ℝ},
    Core X.box.ranges X.graph.state → StrictMono τ → 0 < e →
    (∀ j ≤ m, Core B.box.ranges (C.oldCoefficient v.W e j ∘ v.p)) →
    s.Ordered → s.Square (D := A.rest) v.W.original → v.Widths →
    N.Visible (L.r ∘ τ) → N.Visible (B.chart.values (B.chart.W.monomial e) ∘ τ) →
    (∀ᶠ i in atTop, v.address (B.box.atHit (τ i)) = A.rest.atHit (σ i)) →
    (∀ᶠ i in atTop, |C.site.w (σ i)| ≤ M * N.r i) →
    ∀ᶠ k in atTop, ∀ᶠ n in atTop, ∀ (P : Placement r hσ τ N n k) (S : P.start.Return),
      P.Accurate S → Nonempty (P.Replay S e)

end Hilbert16.Insertion.Vertex.Centre


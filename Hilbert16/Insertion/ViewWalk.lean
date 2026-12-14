module

public import Hilbert16.Insertion.ViewRoot
public import Hilbert16.Insertion.ViewSlot
public import Hilbert16.Insertion.ViewParam

@[expose] public section

/-! The intermediate stages are kept in order. A solve carries
its cleared equation even when the output fields are later discarded. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
namespace View
variable (B S) (hb : Core B.box.ranges B.graph.state) (hs : ∀ f ∈ S, Core B.box.ranges f)

inductive Walk (B : Vertex K) (S : B.fields) (hb : Core B.box.ranges B.graph.state)
    (hs : ∀ f ∈ S, Core B.box.ranges f) : {X : Vertex K} → {L : HitFloor} → {U : X.fields} → View B S X L U →
    {Y : Vertex K} → {J : HitFloor} → {T : Y.fields} → View B S Y J T →
    (ℕ → ℕ) → (Y.points → X.points) → Prop
  | same {X : Vertex K} {L : HitFloor} {U : X.fields} (v : View B S X L U) {T}
      (h : ∀ f ∈ T, Cleared (D := X.chart) (v.W.ring S) L v.p f) :
      Walk B S hb hs v {v with terms := h} id id
  | sub {X : Vertex K} {L : HitFloor} {U : X.fields} (v : View B S X L U) (σ) (hi : StrictMono σ) : Walk B S hb hs v (v.sub σ hi) σ id
  | param {X : Vertex K} {L : HitFloor} {U : X.fields} (v : View B S X L U) (P : Parameter) (hP) :
      Walk B S hb hs v (v.parameter P hP) P.σ (P.old X.box)
  | slot {X : Vertex K} {L : HitFloor} {U : X.fields} (v : View B S X L U) {J} (P : GraphLift X.graph (clock J)) (hP) (hv) :
      Walk B S hb hs v (v.slot P hP hv) P.σ P.old
  | solve {X : Vertex K} {L : HitFloor} {U : X.fields} (v : View B S X L U) {A : X.box.Axis} {f : X.box.Scalar} {t : A.rest.Scalar}
      (ht : A.RootGraph f t) {H : StateGraph X.system A.rest} (hh : K.good H) (he) (hf) (hd)
      {T : (Vertex.of hh).fields} (hT) :
      Walk B S hb hs v (v.restrict hb hs ht hh he hf hd (T := T) hT) id (A.plan t)
  | append {X Y Z : Vertex K} {L J N : HitFloor} {U : X.fields} {T : Y.fields} {R : Z.fields} {u : View B S X L U} {v : View B S Y J T} {w : View B S Z N R}
      {σ τ g p} (h : Walk B S hb hs u v σ g) (k : Walk B S hb hs v w τ p) : Walk B S hb hs u w (σ ∘ τ) (g ∘ p)
  | germ {X Y : Vertex K} {L J : HitFloor} {U : X.fields} {T : Y.fields} {u : View B S X L U} {v : View B S Y J T} {σ g p}
      (h : Walk B S hb hs u v σ g) (he : g =ᶠ[Y.box.nearby] p) : Walk B S hb hs u v σ p

variable {B S hb hs} {σ : ℕ → ℕ} {T : Y.fields} {J : HitFloor} {g : Y.points → X.points}
  {u : View B S X L U} {v : View B S Y J T}

theorem Walk.projects (h : Walk B S hb hs u v σ g) :
    Tendsto g Y.box.nearby X.box.nearby ∧ v.address =ᶠ[Y.box.nearby] u.address ∘ g := by
  induction h with
  | same => exact ⟨tendsto_id,.rfl⟩
  | sub => exact ⟨tendsto_id,.rfl⟩
  | @param X L U v P hp => exact ⟨(Program.param X L U P hp).reads.nearby,.rfl⟩
  | @slot X L U v J P hp hv =>
    exact ⟨(Program.slot X L U P hp hv).reads.nearby,
      v.next_address (Y := Vertex.of hp) (v.W.slot (.one P)) (v.slot_drop P hp hv)⟩
  | solve v ht => exact ⟨ht.nearby,.rfl⟩
  | append _ _ ih ik => exact ⟨ih.1.comp ik.1,ik.2.trans (ik.1.eventually ih.2)⟩
  | germ _ he ih => exact ⟨ih.1.congr' he,ih.2.trans (he.fun_comp _)⟩

end View
end Hilbert16.Insertion

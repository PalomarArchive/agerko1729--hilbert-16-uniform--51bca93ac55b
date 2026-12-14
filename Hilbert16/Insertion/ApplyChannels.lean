module

public import Hilbert16.Insertion.ReadJets
public import Hilbert16.Interior.BridgeElimination
public import Hilbert16.Insertion.Recursive

@[expose] public section

/-! Connect independent transfer channels to exact elimination. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.GraphRules
open Elimination
variable {K : GraphRules} {B : Chart} {F : B.Scalar}

theorem Signed.treatable (h : K.Signed B F) (W : K.WidthRules) (U : K.Parameters) (V : K.Recursive) :
    ∃ g : B.Scalar, Treatable B.box g ∧ B.box.SameZeros F g := by
  have hc := constructions W U V
  rcases h.order with he|⟨⟨T⟩⟩
  · have ht : Tendsto F B.box.ranges (𝓝 0) :=
      tendsto_const_nhds.congr' (he.symm.filter_mono B.box.ranges_le_nearby)
    exact ⟨F,hc.treatable (B := B) ⟨h,Box.bounded_of_limit ht⟩,
      Eventually.of_forall fun _ => Eventually.of_forall fun _ => Iff.rfl⟩
  exact ⟨_,hc.treatable (B := B) ⟨h.normalize T.order,Box.bounded_of_limit T.limit.self_of_nhds⟩,B.W.same _ _⟩

end Hilbert16.Insertion.GraphRules

namespace Hilbert16.Interior.Bridge
open Elimination Insertion

def InitialElimination (R : Rings := physicalRings) : Prop := ∀ {n : ℕ} {z : ℕ → Fin n → ℝ} (C : Flagged z) (g : C.box.Scalar), g ∈ R.ring C →
  ∃ (σ : ℕ → ℕ) (hs : StrictMono σ) (f : C.box.Scalar), Treatable (C.box.sub σ hs) f ∧ (C.box.sub σ hs).SameZeros g f

variable {R : Rings}

theorem initial_of_rules (K : GraphRules) (W : K.WidthRules) (U : K.Parameters) (V : K.Recursive)
    (h : ∀ {n : ℕ} {z : ℕ → Fin n → ℝ} (C : Flagged z), K.good (baseGraph C) ∧
      R.ring C ≤ K.algebra (baseGraph C).chart) : InitialElimination R := by
  intro n z C g hg
  obtain ⟨ha,hb⟩ := h C
  obtain ⟨f,hf,he⟩ := (GraphRules.Signed.intro (baseGraph C) ha (hb hg)).treatable W U V
  exact ⟨id,strictMono_id,f,hf,he⟩

theorem Atom.Channels.ready {a : Atom} (h : a.Channels R) (hu : InitialElimination R) : a.Ready := by
  intro n q f hf z hi _ C
  have ht := h.poly (C := C) (Eventually.of_forall fun i => (hi (C.σ i)).1) hf
  obtain ⟨g,hg,he⟩ := ht (ContinuousLinearMap.id ℝ ℝ)
  obtain ⟨σ,hs,k,hk,he'⟩ := hu C g hg
  refine ⟨σ,hs,k,hk,?_⟩
  filter_upwards [hs.tendsto_atTop.eventually (eventually_bind.mp he),he'] with i hi hi'
  filter_upwards [hi,hi'] with w hw hw'
  change g w = f (C.back w) at hw
  change f (C.back w) = 0 ↔ k w = 0
  rwa [← hw]

theorem tests_of_channels {T : Set Atom} (h : ∀ a ∈ T, a.Channels R) (hu : InitialElimination R) : Tests T :=
  fun _ ha => Atom.Channels.ready (ha.channels h) hu

end Hilbert16.Interior.Bridge

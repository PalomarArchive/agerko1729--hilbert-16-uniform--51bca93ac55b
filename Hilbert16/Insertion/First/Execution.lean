module

public import Hilbert16.Insertion.First.Adjusted

@[expose] public section

/-! Execute the ordered stack on the first solution,
retaining the full reconstructed system as input fields. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre.Placement
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    {C : X.Centre F A m} {B : Vertex K} {T : B.fields} {L : HitFloor}
    {v : View C.lower {C.C.H} B L T} {s : v.Surface} {t : C.Raised (input_goes v)}
    {r : Trials v s t} {σ τ : ℕ → ℕ} {hσ : StrictMono σ} {N : HitFloor}
    {n k : ℕ} (P : Placement r hσ τ N n k)

variable (S : P.start.Return)
    (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
    (hb : Core X.box.ranges X.graph.state) (hτ : Tendsto τ atTop atTop)
    (hv : N.Visible (L.r ∘ τ)) (hu : v.Widths) (ha : P.Accurate S)

abbrev equations := r.value n ∘ S.p
abbrev Run (ξ : ℕ → S.Y.points) (b : ℝ) :=
  S.setup.Execution (P.budget S) ξ (P.equations S) (P.outer_fields S) v.states (P.shadowHits S) b

include hτ in
theorem places : v.W.trace v.states ∘ P.shadowHits S =ᶠ[atTop] P.locations S :=
  (v.states_eq.filter_mono B.box.ranges_le_nearby).comp_tendsto (B.box.hits.comp (hτ.comp S.index_inc.tendsto_atTop))

include d w a hb hτ hv hu ha in
theorem fields_available : S.Y.available (P.outer_fields S) := by
  have h := P.outer_program d w a hτ hv hu S hb P.source P.source_visible
    (ha.visible.transfer (P.source_visible.pull S.index_inc.tendsto_atTop))
  apply h.available d w a
  rintro _ rfl
  exact C.field

theorem outer_up {g} (hg : C.UpTerm (input_goes v) g) : g ∘ S.p ∈ P.outer_fields S :=
  .inr ⟨_,.inr ⟨_,hg,rfl⟩,rfl⟩

include d w a hb hτ hv hu ha in
theorem execute (h : C.Adjusted (input_goes v) t S.setup (P.budget S) S.p (P.locations S) k)
    {b c : ℝ} (hk : 0 < (k:ℝ)) (hc : c ≤ k) (hn : k ≤ n)
    (he : v.W.Executable s.F N v.states (B.native ∘ B.box.atHit ∘ τ) b c) :
    ∃ ξ, S.setup.project ∘ ξ = P.locations S ∧
      Implicit.Rate atTop (clock (P.budget S)) k (fun i => ξ i - S.Y.box.atHit i) ∧ Nonempty (P.Run S ξ b) := by
  obtain ⟨ξ,hξ,hh⟩ := h.lift
  have hf (u : s.E →L[ℝ] ℝ) (j) :
      JetRate atTop (clock (P.budget S)) S.Y.box.atHit 0 j k (u ∘ r.value n ∘ S.p - u ∘ P.equations S) := by
    rw [equations,sub_self]; exact JetRate.zero
  have hm := h.«matches» d w hb hξ hk s.core r (Nat.cast_le.mpr hn)
    (P.fields_available S d w a hb hτ hv hu ha) (P.outer_computed d w S hb) (fun _ => P.outer_up S) hf (P.outer_zero S) hh
  refine ⟨ξ,hξ,hh,he S.index_inc.tendsto_atTop (hm.weaken hc) ?_⟩
  rw [hξ]
  exact (P.places S hτ).symm

end Hilbert16.Insertion.Vertex.Centre.Placement


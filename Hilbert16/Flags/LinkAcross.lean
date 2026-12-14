module

public import Hilbert16.Flags.LinkGate
public import Hilbert16.Flags.LinkViews
public import Hilbert16.Flags.Variations.ThreadCarry

@[expose] public section

/-! All transition and active tests needed to carry expansion trees through a regular solve. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.RealProfile
open Transfer Complexify Layout Layout.Deck
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ} {P : Profile n ι}
  {g : α → ℂ × (ι→ℂ) → ι→ℂ} {M : ℝ}
attribute [local irreducible] Moving.points sampleBorder
local notation "Y" => (ι→ℂ)
local notation "b" => P.ordinary L bg
local notation "G" => rawGate L bg y P g b
local notation "R" => rawTriple L bg y P g b

variable [l.NeBot] {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
    {F : (ι→ℂ)→L[ℂ]ℂ} {g' : α→ℂ×(ι→ℂ)→ι→ℂ}
local notation "N" => P.step v D
local notation "R'" => rawTriple L bg y N g' (Profile.ordinary N L bg)
variable (h : Readiness L bg y P g M) (h' : Readiness L bg y (P.step v D) g' M)
    (hf : ∀ w ∈ (P.step v D).offsets,w-F w • v ∈ P.offsets)
variable {C : L.Register bg y} {J : Set (ι→ℂ)}
local notation "𝒯" => (P.motion L bg v)
local notation "𝓑" => lift y
include h h' hf

variable (t : PanelGate l)
local notation "𝓡" => (GateTriple.register R t)
local notation "𝓕" => (fun u => Register.observed h.context (GateTriple.register R' u))

theorem Readiness.next_across (hs : P.Safety C) (hv : P.Limited C v) (hsub : (𝓡).Fewer C)
    (hl : C.Linked) (hw : C.Watches h.context) (hx : P.valid L bg C J) (hy : 𝓑∈J)
    (E : (𝒯).Derivative L bg D C J) (ht : C.Limits E.tree (E.tree.centerValue 𝓑)) :
    ∀ᶠ u in atTop,P.Across C (𝓕 u) J v D F ∧
      ∀ i : Fin (n+1),∀ j ∈ (𝓕 u).edge i.val,P.retie L bg i v F j∈(𝓡).restrictions.edge i.val := by
  filter_upwards [h.next_links h' hf t hs hv hsub,h.next_sights h' hf t] with u he ha
  have hH : ((R').register u).Linked := rawTriple_linked u
  refine ⟨⟨fun i => Profile.observed_link_fields h.context hl hw hsub he hH ?_,?_⟩,?_⟩
  · intro a hx
    refine (((R').register u).fields_at).mpr fun s hs => ?_
    obtain ⟨z,hz,hz'⟩ := ha i hs
    exact hz'.tests (C.fields_at.mp hx z (hsub.1 _ hz))
  · intro i j hj
    obtain ⟨_,he⟩ := he i j hj
    obtain ⟨hp,side,hb⟩ := hH _ _ hj
    exact he.crossed hb hp.1 hsub h.context hl hw (hx.2 v) hs h.ready hx hy
      h'.ready.2.1 h'.ready.2.2.1 E ht
  intro i j hj
  obtain ⟨_,he⟩ := he i j hj
  obtain ⟨hp,side,hb⟩ := hH _ _ hj
  exact he.retie hb hp.1 ⟨fun _ _ h => h,fun _ _ h => h⟩

end Hilbert16.Flags.RealProfile

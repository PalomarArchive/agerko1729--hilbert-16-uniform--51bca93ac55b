module

public import Hilbert16.Flags.LinkSupport
public import Hilbert16.Flags.Intrinsic.NextSights
public import Hilbert16.Flags.Variations.SourceTriple

@[expose] public section

/-! Every sufficiently late collection of comparison tests revisits the prescribed earlier tests. -/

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
local notation "Z" => GateRegister.samples G t
local notation "E" => GateRegister.individuals G t
local notation "S" => GateTriple.groups R t

theorem Readiness.supports_links : ∀ᶠ u in atTop,P.SupportsLinks v D F Z E S M u := by
  have hq (B p : ℝ) (hp : 2≤p) : ∀ᶠ A in atTop,∃ V ∈ l,∃ d,M≤A ∧ P.LinkOrder v D F Z E S A B p d V := by
    have he : 2≤p+1 := by linarith
    filter_upwards [eventually_ge_atTop M,h.returns t B (p+1+1) (by linarith),
      Profile.prepared_pulses (B:=B) h.context hf h.prepared h'.prepared he,h'.prepared B (p+1) he]
      with A hA hr hs ht
    obtain ⟨k,hk,W,hW,_,hr⟩ := hr
    obtain ⟨d,V,hV,hd⟩ := Profile.link_order hs ht ⟨k,hk,W,hW,hr⟩
    exact ⟨V,hV,d,hA,hd⟩
  filter_upwards [PanelGate.gate_with_order hq] with u hu A B p d k hp he
  obtain ⟨V,_,hv,a,ha,hA,h₁⟩ := hu A B p d k hp he
  exact ⟨hA,h₁.mono hv ha⟩

theorem Readiness.next_links (hs : P.Safety C) (hv : P.Limited C v) (hsub : ((R).register t).Fewer C) :
    ∀ᶠ u in atTop,∀ i : Fin (n+1),∀ j ∈ ((R').register u).edge i.val,
      ∃ tr,P.PassageLink Z E S i v D F j.before j.after tr j.l := by
  let a : PanelGate l := { PanelGate.basic l M with restore := fun _ _ _ d => d }
  filter_upwards [h.supports_links h' hf t,eventually_ge_atTop a] with u hu ha
  have hT := rawTriple_source (t:=u) h'.ready h'.carrier ha.2.2.1
  exact hT.links hu h.ready h'.ready hf hs hv hsub h.context

end Hilbert16.Flags.RealProfile

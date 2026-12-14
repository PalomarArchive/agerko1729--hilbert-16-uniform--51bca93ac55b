module

public import Hilbert16.Flags.Intrinsic.TipSymmetry
public import Hilbert16.Flags.Intrinsic.PreparedDeck

@[expose] public section

/-! Regularity of a triangular profile at the centre, on the
real seam, and on all sufficiently accurate test packets. -/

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

structure Readiness (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ)
    (y : ι → ℝ) (P : Profile n ι) (g : α → ℂ × Y → Y) (M : ℝ) : Prop where
  context : L.FreezeContext M y bg
  reflects : P.Reflects y
  tip : P.TipSymmetry
  sectionAt : ∀ B,Section L B y bg P g y
  ready : P.OrdinaryReady (lift y)
  prepared : Prepared P L bg y

namespace Readiness
variable (h : Readiness L bg y P g M)
include h

lemma symm : ∀ᶠ z in 𝓝 (lift y),b (star z)=star (b z) :=
  h.tip.ordinary h.ready h.reflects

lemma carrier (B : ℝ) : Carrier L B y bg P g y := (h.sectionAt B).toCarrier

variable [l.NeBot] (t : PanelGate l)

omit h in
theorem empty (hc : L.FreezeContext M y bg) : Readiness L bg y .empty starts M :=
  ⟨hc,trivial,trivial,fun _ => Section.empty,trivial,Prepared.empty hc⟩

theorem step {v : Y} {D : Tree n Y (n+1)} {u : α→ℂ×Y→Y} {F : Y→L[ℂ]ℂ}
    (hr : (P.step v D).Reflects y) (ht : (P.step v D).TipSymmetry)
    (hs : ∀ B,Section L B y bg (P.step v D) u y) (ho : (P.step v D).OrdinaryReady (lift y))
    (hp : PivotPrepared P L bg y v D) (hf : ∀ w ∈ (P.step v D).offsets,w-F w • v ∈ P.offsets) :
    Readiness L bg y (P.step v D) u M :=
  ⟨h.context,hr,ht,hs,ho,Prepared.step h.context h.prepared hp hf⟩

theorem mirrored : ((R).register t).Mirrored :=
  rawTriple_mirrored t h.ready.analytic h.ready.value h.symm h.context

variable {B p B₀ U q : ℝ} {N : ℕ} (hu : 2 ≤ U) (hb : B₀ ≤ B) (hp : U < p)
include hu hb hp

theorem stable : ∀ᶠ A in atTop,∀ᶠ d in atTop,∀ᶠ k in atTop,
    Stability L bg P g b y y ((G).samples t) ((G).individuals t) M A B p B₀ U q d k N hu :=
  rawGate_stable hu hb h.ready.analytic h.ready.value h.symm (h.carrier B) hp t

theorem accepts (hn : p ≤ (N:ℝ)) : ∀ᶠ A in atTop,∀ᶠ d in atTop,∀ᶠ k in atTop,
    Accepts L bg P g b y y ((G).samples t) ((G).individuals t) M A B p B₀ U q d k N hu := by
  filter_upwards [h.stable (N:=N) (q:=q) t hu hb hp,Prepared.data h.context h.prepared h.reflects B p (hu.trans hp.le) N hn] with A hg hd
  filter_upwards [hg,hd] with d hg hd
  filter_upwards [hg,hd] with k hg hd
  intro β m hm a ha φ hφ
  have hv := hd ha ((h.carrier (B+2)).fromPilot (hφ (B+2)) ha).1
  exact ⟨hv,hg ha hφ hv⟩

end Readiness
end Hilbert16.Flags.RealProfile

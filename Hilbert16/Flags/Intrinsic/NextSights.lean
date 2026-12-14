module

public import Hilbert16.Flags.Intrinsic.ActiveGate
public import Hilbert16.Flags.SeamReadiness

@[expose] public section

/-! Each new active sight refines an earlier one after
restriction of the anchor and a finite accuracy increase. -/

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
include h h' hf

theorem Readiness.next_sights (t : PanelGate l) :
    ∀ᶠ s in atTop,∀ i,((R').register s).active i ⊆ ((R).register t).restrictions.active i := by
  have hq (B p : ℝ) (hp : 2 ≤ p) : ∀ᶠ A in atTop,∃ V ∈ l,∃ d,(N).LiftsTo ((R).register t) A B p V d := by
    have he : 2≤p+1 := by linarith
    filter_upwards [eventually_ge_atTop (0:ℝ),h.returns t B (p+1+1) (by linarith),
      Profile.prepared_pulses (B:=B) h.context hf h.prepared h'.prepared he] with A hA hr hs
    obtain ⟨k,hk,W,hW,_,hr⟩ := hr
    exact hs.lifts h.context hA he ⟨k,hk,W,hW,hr⟩
  filter_upwards [PanelGate.gate_with_order hq,PanelGate.restores (l:=l)] with s hs ht i u hu
  rcases hu with ((⟨x,⟨d,k,hx,he,ha⟩,rfl⟩|⟨x,⟨k,hx,he⟩,rfl⟩)|⟨_,⟨x,d,k,q,hx,he,ha,_,rfl⟩,rfl⟩)
  · obtain ⟨V,_,hv,a,hh,h₀,h₁⟩ := hs _ _ _ _ _ x.hU he
    obtain ⟨w⟩ := GeneratesRay.arrives hx
    let _ := x.T.moving.nonempty_zone 0 0
    exact h₁ (w.landing.lower h₀ hh) (by rw [w.anchor]; exact .of_forall fun _ => hv ha)
      (w.follows x.hc x.hA x.hU (x.hv i))
  · obtain ⟨V,hV,_,a,hh,h₀,h₁⟩ := hs _ _ _ _ _ x.H.low he
    obtain ⟨w⟩ := Generates.arrives hx (h'.carrier x.B) (ht _ _ _ _ _ x.H.low he)
    let _ : x.m.NeBot := hx.choose_spec.1
    let _ := late.nonempty (m:=x.m) x.B
    exact h₁ (w.origin.landing.lower h₀ hh) (w.origin.far.eventually hV) (w.follows i)
  · obtain ⟨V,_,hv,a,hh,h₀,h₁⟩ := hs _ _ _ _ _ x.hU he
    obtain ⟨w⟩ := GeneratesBatch.arrives hx q
    let _ := (x.T.delay q).nonempty_zone 0 0
    exact h₁ (w.landing.lower h₀ hh) (by rw [w.anchor];exact .of_forall fun _ => hv ha)
      (w.follows x.hc x.hA x.hU ((x.delay q).tests.trial i))

end Hilbert16.Flags.RealProfile

module

public import Hilbert16.Flags.Intrinsic.RawSymmetry
public import Hilbert16.Flags.Variations.RawSource
public import Hilbert16.Flags.Variations.SourceSweep

@[expose] public section

/-! Fixed forward rays and moving samples admit a common
description using the independent targets. -/

noncomputable section
open Function Filter Set Topology 
namespace Hilbert16.Flags.RealProfile
open Transfer Complexify Layout Layout.Deck
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m e : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {y : ι→ℝ}
  {M A B U p : ℝ} {d k r : ℕ} {P : Profile n ι} {W : Set α} {g : α→ℂ×(ι→ℂ)→ι→ℂ}
local notation "Y" => (ι→ℂ)
local notation "X" => Point n (ι→ℂ)
local notation "b" => (P.ordinary L bg)
attribute [local irreducible] sampleBorder Moving.points
variable [l.NeBot] (ho : P.OrdinaryReady (lift y))
variable {t : PanelGate l}
local notation "𝕋" => (rawTriple L bg y P g b)
local notation "𝒟" => (GateRegister.samples (rawGate L bg y P g b) t)
local notation "ℱ" => (GateRegister.individuals (rawGate L bg y P g b) t)
local notation "𝒲" => (GateTriple.groups 𝕋 t)
include ho

theorem rawTriple_source (hg : ∀ B,Carrier L B y bg P g y) (hr : ∀ A B p d,d≤t.restore A B p d) :
    P.SourceSet 𝒟 ℱ 𝒲 t := by
  constructor
  · rintro i s ((⟨F,hF,e,he,hs,rfl⟩|⟨F,hF,_,_,rfl⟩)|⟨F,hF,rfl⟩)
    · exact deck_sourced ho hg hr hF hs he
    · exact fixed_sourced ho hF i
    exact group_sourced ho hF i
  rintro i j ((⟨F,hF,k,hk,rfl⟩|⟨F,hF,k,hk,e,he,hs,rfl⟩)|⟨F,hF,k,hk,s,hs,_,rfl⟩)
  · have hu := Fin.ext hk
    subst k
    exact ⟨_,(fixed_sourced ho hF i).mono (F.T.moving.narrow_flank i 0)⟩
  · have hu := Fin.ext hk
    subst k
    exact ⟨_,deck_sourced ho hg hr hF hs.1 he⟩
  have hu := Fin.ext hk
  subst k
  exact ⟨_,(group_sourced ho hF i).mono hs⟩

end Hilbert16.Flags.RealProfile

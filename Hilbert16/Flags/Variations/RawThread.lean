module

public import Hilbert16.Flags.Variations.SourceTriple
public import Hilbert16.Flags.Variations.ThreadDerivative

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

variable {u : PanelGate l} {v : ι→ℂ} (hc : L.FreezeContext M y bg)
local notation "𝓒" => (Register.observed hc (GateTriple.register 𝕋 t))
local notation "𝓡" => (Register.observed hc (GateTriple.register 𝕋 u))

include hc in
theorem rawTriple_threaded (hg : ∀ B,Carrier L B y bg P g y)
    (hr : ∀ A B p d,d≤u.restore A B p d) (h : t ≤ u) (he : P.SupportsSweeps 𝒟 ℱ 𝒲 u)
    (hs : P.Safety 𝓒) (hv : P.Limited 𝓒 v) : P.Threaded 𝓒 𝓡 v := by
  have hl := rawTriple_linked (L:=L) (bg:=bg) (y:=y) (P:=P) (g:=g) («b»:=b) t
  have h₁ := rawTriple_source ho hg hr
  have h₂ := (𝕋).fewer h
  refine ⟨h₂.observed hc,hl.observed hc,fun i j hj => ?_⟩
  exact h₁.sweep hc ho hs hv (((𝕋).register t).extra_observed hc) he (h₂.refines.linked hl) hj

end Hilbert16.Flags.RealProfile

module

public import Hilbert16.Flags.FibreTrial
public import Hilbert16.Flags.FibreField

@[expose] public section

/-! The moving tests induced by a single anchor with a family
of receding inputs use the same geometric margins and buffer. -/

noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}

namespace Deck
variable {D : L.Deck (l ×ˢ m) ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {A p ε δ : ℝ} {d k : ℕ} {i : Fin (n+1)}
local notation "Ω" => late (SProd.sprod l m) B
local notation "P" => D.sample bg B

variable {M : ℝ} 
local notation "X" => D.sample bg B
local notation "R" => D.stage bg B
local notation "V" => D.shift bg
local notation "b" => (fun ε t => background bg (V ε t))
local notation "b₀" => (background bg D.seed)

variable {U q R₀ : ℝ} {T : L.Roaming (l ×ˢ m) A R₀ U q 0}
local notation "ℛ" => Moving.points T 0 (Moving.zone T i)

local notation "t" => (Fin.val i+1)
local notation "F" => D.actual bg ε t

variable [l.NeBot] [m.NeBot] (h : D.At bg ε T) (hR : R₀ ≤ B)
  (H : D.Data bg y M A B p d k) (hu : U < p) (G : D.Bounds bg y A B p U ε d)

open Moving RealProfile

variable (hU : 2 ≤ U) (K : D.Charges bg A B p ε)
variable (base : (α × β) × ℂ → Point n (ι→ℂ))
local notation "W" => (D.phase bg ε)
local notation "Z" => D.route bg ε base
variable (he : D.Held bg A B p ε d) (hr : D.Batches bg y d) (h₀ : D.a=Prod.fst)
attribute [local irreducible] sampleBorder

def OnFibre (a : α) := (T.fibre a).ProfileTest bg y (fun j => focus a (W j))
    (fun j => focus a (Z j)) (fun j => focus a (D.raw bg j))

include h hR H hu G K he hr h₀
theorem Bounds.fibres : ∀ᶠ a in l,OnFibre (D:=D) (T:=T) (ε:=ε) (bg:=bg) (y:=y) base a := by
  have hb := G.profile h hR H hu K base
  filter_upwards [eventually_all.mpr (fun i => G.fibre_trial (i:=i) h hR H hu he hr h₀),
    eventually_all.mpr (fun i => (G.rapid (i:=i) h hR H hu).fibre),eventually_all.mpr (fun i => (hb.restore i).fibre),
    eventually_all.mpr (fun i => (hb.read i).fibre)] with a hv ht hs hR
  refine ⟨hv,ht,hs,hR,?_,Moving.Tracks.sidePhase ht,comparable ht⟩
  exact Moving.Restores.weights hs ht hv H.context (H.fixed.pos.trans_le H.ample)

end Deck
end Hilbert16.Flags.Layout

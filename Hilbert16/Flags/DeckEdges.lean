module

public import Hilbert16.Flags.DeckRoute
public import Hilbert16.Flags.Panels

@[expose] public section

/-! A registered junction samples the two adjacent raw rows
and the raw parent phase. -/

noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}

namespace Deck
variable {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {A p ε δ : ℝ} {d k : ℕ} {i : Fin (n+1)}
local notation "Ω" => late m B
local notation "P" => D.sample bg B

variable {M : ℝ} 
local notation "X" => D.sample bg B
local notation "R" => D.stage bg B
local notation "V" => D.shift bg
local notation "b" => (fun ε t => background bg (V ε t))
local notation "b₀" => (background bg D.seed)

variable {U q R₀ : ℝ} {T : L.Roaming m A R₀ U q 0}
local notation "ℛ" => Moving.points T 0 (Moving.zone T i)

local notation "C" => D.channel bg i T
local notation "t" => (Fin.val i+1)
local notation "g" => D.actual bg ε t

variable [l.NeBot] [m.NeBot] (h : D.At bg ε T) (hR : R₀ ≤ B)
  (H : D.Data bg y M A B p d k) (hu : U < p) (G : D.Bounds bg y A B p U ε d)

variable (hU : 2 ≤ U) (K : D.Charges bg A B p ε)
variable (base : β × ℂ → Point n (ι→ℂ))
local notation "P₀" => (D.raw bg i)
local notation "W₀" => (coord i ∘ P₀)
local notation "W" => (D.phase bg ε)

local notation "Z" => D.route bg ε base
local notation "P₁" => D.previous bg base i
variable {s : Filter (β × ℂ)}
attribute [local irreducible] sampleBorder

def junction (D : L.Deck m ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (base : β × ℂ → Point n (ι→ℂ)) (i : Fin (n+1))
    (s : Filter (β × ℂ)) (hs : Tendsto (re ∘ coord i ∘ D.raw bg i) s atTop) : Junction n (ι→ℂ) :=
  ⟨β × ℂ,s,coord i ∘ D.raw bg i,hs,D.raw bg i,D.previous bg base i⟩

def Inward (D : L.Deck m ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (y : ι→ℝ) (B A p : ℝ) (i : Fin (n+1))
    (s : Filter (β × ℂ)) := (∀ η>0,s ≤ D.overlap bg B i A p η) ∧ Tendsto (D.raw bg i) s (L.sampleBorder y bg i false)

include h hR H hu G hU in
theorem Bounds.inward : D.Inward bg y B A p i (T.narrow i 0) :=
  ⟨(G.narrow h hR H).1,G.incoming h hR H hu hU⟩

include h hR H hu G K in
theorem Bounds.narrow_large : Tendsto (re ∘ W₀) (T.narrow i 0) atTop := by
  have hs := (G.phases h hR H hu K).2.2.narrow_large i 0
  exact hs.congr' ((G.narrow h hR H).2.1.fun_comp (re ∘ coord i))

include h hR H G in
lemma Bounds.crosses {F : Tree n (ι→ℂ) (i.val+1)} (hs : s = T.narrow i 0 ∨ s = T.flank i 0)
    (ht : Tendsto (re ∘ W₀) s atTop) (hf : (D.junction bg base i s ht).crosses F) :
    Tree.Crossing (Z t) (Z i.val) (W i) s F := by
  exact fun d => G.passage h hR H base hs d (hf d)

end Deck
end Hilbert16.Flags.Layout


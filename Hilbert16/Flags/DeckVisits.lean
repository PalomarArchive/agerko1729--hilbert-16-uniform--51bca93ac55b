module

public import Hilbert16.Flags.DeckSight
public import Hilbert16.Flags.DeckEdges

@[expose] public section

/-! Registration of the active samples and their inward junctions
gives all moving visits of the restored profile. -/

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


variable {J : Set (ι→ℂ)} (Q : L.Register bg y)

def Data.Accepted : Prop :=
  (∀ i, H.sight i ∈ Q.active i) ∧
  (∀ i s (hs : Tendsto (re ∘ coord i ∘ D.raw bg i) s atTop),
    D.Inward bg y B A p i s → D.junction bg base i s hs ∈ Q.edge i.val)

include h hR H hu G hU K
theorem Bounds.visits (hj : J ∈ 𝓝 (lift y)) (hb : Tendsto (Prod.snd ∘ base) Ω (𝓝 (lift y)))
    (hC : H.Accepted base Q) : T.Visits W Z Q.panel J := by
  refine ⟨?_,?_,h.endpoints hR base hj hb,(G.phases h hR H hu K).2.2⟩
  · rintro i _ ⟨F,hF,rfl⟩
    exact G.near h hR H hu hU K (Q.fields_at.mp hF.root _ (hC.1 i))
  intro i F hF
  have hl := G.narrow_large h hR H hu K (i:=i)
  exact G.crosses h hR H base (.inl rfl) hl
    (hF.checked.2.1 _ (hC.2 i _ hl (G.inward h hR H hu hU)))

end Deck
end Hilbert16.Flags.Layout


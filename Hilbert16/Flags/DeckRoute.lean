module

public import Hilbert16.Flags.DeckRestore

@[expose] public section

/-! On either kind of junction the two adjacent inputs agree
exactly with the raw registered inputs. -/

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

def route (D : L.Deck m ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (ε : ℝ) (base : β × ℂ → Point n (ι→ℂ)) :
    ℕ → β × ℂ → Point n (ι→ℂ)
  | 0 => base
  | v+1 => D.actual bg ε (v+1)

def previous (D : L.Deck m ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (base : β × ℂ → Point n (ι→ℂ)) (i : Fin (n+1)) :=
  if i = 0 then base else D.raw bg (prev i)

local notation "Z" => D.route bg ε base
local notation "P₁" => D.previous bg base i

omit [m.NeBot] [l.NeBot] [Fintype ι] in
lemma previous_eq {s : Filter (β × ℂ)} (hh : D.actual bg ε ((prev i).val+1) =ᶠ[s] D.raw bg (prev i)) :
    Z i.val =ᶠ[s] P₁ := by
  unfold previous
  split
  · subst i;exact .rfl
  have hi : i.val = (prev i).val+1 := by
    have hz : 0 < i.val := Fin.pos_iff_ne_zero.mpr ‹i ≠ 0›
    change _ = i.val-1+1;omega
  rw [hi]
  exact hh

include h hR H G
lemma Bounds.actual_pair {s : Filter (β × ℂ)} (hs : s = T.narrow i 0 ∨ s = T.flank i 0) :
    (∀ η>0,s ≤ D.overlap bg B i A p η) ∧ Z t =ᶠ[s] P₀ ∧ Z i.val =ᶠ[s] P₁ ∧ W i =ᶠ[s] W₀ := by
  have hx : (∀ η>0,s ≤ D.overlap bg B i A p η) ∧
      g =ᶠ[s] D.raw bg i ∧ D.actual bg ε ((prev i).val+1) =ᶠ[s] D.raw bg (prev i) := by
    rcases hs with rfl | rfl
    · exact G.narrow h hR H
    exact G.flank h hR H
  exact ⟨hx.1,hx.2.1,previous_eq base hx.2.2,hx.2.1.fun_comp _⟩

lemma Bounds.passage {s : Filter (β × ℂ)} (hs : s = T.narrow i 0 ∨ s = T.flank i 0)
    {F : Tree n (ι→ℂ) (i.val+1)} (d : ℝ)
    (hf : Expansion.Estimate s (re ∘ W₀) (Tree.crossingError P₀ P₁ W₀ F d) d) :
    Expansion.Estimate s (re ∘ W i) (Tree.crossingError (Z t) (Z i.val) (W i) F d) d := by
  obtain ⟨_,hb,ha,hz⟩ := G.actual_pair h hR H base hs
  obtain ⟨K,hK⟩ := hf
  refine ⟨K,?_⟩
  filter_upwards [hb,ha,hz,hK] with x hb ha hz hK
  simpa only [Tree.crossingError,Expansion.Collars.errorAt,comp_apply,Pi.sub_apply,Finset.sum_apply,Pi.mul_apply,
    Expansion.weight,hb,ha,hz] using hK

omit [m.NeBot] G H in
lemma At.endpoints {J : Set (ι→ℂ)} (hj : J ∈ 𝓝 (lift y)) (hb : Tendsto (Prod.snd ∘ base) Ω (𝓝 (lift y))) :
    ∃ K ⊆ J,T.Endpoints Z K := by
  obtain ⟨r,hr,hk⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hj
  exact ⟨_,hk,isCompact_closedBall _ _,(hb.mono_left (h.late (i:=0) hR)).eventually (Metric.closedBall_mem_nhds _ hr)⟩

include hu hU
attribute [local irreducible] sampleBorder
lemma Bounds.incoming : Tendsto P₀ (T.narrow i 0) (L.sampleBorder y bg i false) :=
  ((G.trial h hR H hu).narrow H.context hU).congr' (G.narrow h hR H).2.1

end Deck
end Hilbert16.Flags.Layout


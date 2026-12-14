module

public import Hilbert16.Flags.ProfileLink
public import Hilbert16.Flags.Intrinsic.JunctionRestriction

@[expose] public section

/-! Coordinated trials of adjacent restored inputs along a real
line segment. The phase is taken from the moving upper input. -/

noncomputable section
open Filter Function Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response TrialSegment Spectrum Implicit
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {side : Bool} {y : ι→ℝ}
local notation "Y" => (ι→ℂ)
local notation "X" => Point n (ι→ℂ)
local notation "ℬ" => L.sampleBorder y bg i side
variable {M A B C p : ℝ} {d : ℕ}
attribute [local irreducible] sampleBorder

namespace Profile
variable (P : Profile n ι) (L bg i) (v : ι→ℂ) (F : (ι→ℂ) →L[ℂ] ℂ) (j : Junction n (ι→ℂ))
local notation "Δ" => (fun x => stride F (j.before x) (j.after x))
local notation "Γ" => (fun x => P.swing L bg i v (j.after x))
local notation "𝒢" => (fun x => P.arc L bg i v (j.before x))

def chordBefore (x : j.ι × ℝ) := 𝒢 x.1 (((x.2:ℂ)-1)*Δ x.1)
def chordAfter (x : j.ι × ℝ) := Γ x.1 ((x.2:ℂ)*Δ x.1)

local notation "u" => (P.chordBefore L bg i v F j)
local notation "w" => (P.chordAfter L bg i v F j)
local notation "m₀" => (map (insertChord 0 Δ) (zone j.l))
local notation "m₁" => (map (insertChord (-Δ) Δ) (zone j.l))

def ChordBound := ∃ C,∀ᶠ x in zone j.l,|height i (u x)-(j.phase x.1).re|≤C

lemma ChordBound.large (h : P.ChordBound L bg i v F j) : Tendsto (height i ∘ u) (zone j.l) atTop := by
  obtain ⟨C,hC⟩ := h
  have ht : Tendsto (re ∘ j.phase ∘ Prod.fst) (zone j.l) atTop := j.large.comp tendsto_fst
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [hC,ht.eventually_ge_atTop (b+C)] with x h ht
  change b+C ≤ (j.phase x.1).re at ht
  change b ≤ height i (u x)
  linarith [neg_le_of_abs_le h]

def chordEdge (h : P.ChordBound L bg i v F j) : Junction n Y where
  ι := j.ι × ℝ
  l := zone j.l
  phase := coord i ∘ u
  large := ChordBound.large L bg i P v F j h
  before := u
  after := w

lemma chordEdge_before : (uncurry 𝒢 ∘ insertChord (-Δ) Δ)=u := by
  funext x
  change 𝒢 x.1 (-Δ x.1 + (x.2:ℂ)*Δ x.1) = 𝒢 x.1 (((x.2:ℂ)-1)*Δ x.1)
  rw [sub_mul,one_mul,sub_eq_add_neg,add_comm]

lemma chordEdge_after : (uncurry Γ ∘ insertChord 0 Δ)=w := by
  funext x
  change Γ x.1 (0 + (x.2:ℂ)*Δ x.1) = Γ x.1 ((x.2:ℂ)*Δ x.1)
  rw [zero_add]

lemma chordEdge_map_before : map (uncurry 𝒢) m₁ = map u (zone j.l) := by
  rw [map_map,chordEdge_before]

lemma chordEdge_map_after : map (uncurry Γ) m₀ = map w (zone j.l) := by
  rw [map_map,chordEdge_after]

end Profile
end Hilbert16.Flags.Layout




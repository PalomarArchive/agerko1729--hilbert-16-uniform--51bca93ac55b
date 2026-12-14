module

public import Hilbert16.Flags.Variations.Chord

@[expose] public section

/-! Three rows suffice for a secant. The same lower order
works for every step taken inside the original family of discs. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.TrialSegment
open Implicit Spectrum
variable {κ X : Type} {l : Filter κ} {m : Filter (κ × ℂ)} {Z c s : κ → ℂ}
  {γ : κ → ℂ → X} {F G : X → ℂ} {a b : ℝ} {v : (X → ℂ) → X → ℂ}
  {S : Set (X → ℂ)}
local notation "U" => Complex.re ∘ Z

def OnDisc (m : Filter (κ × ℂ)) (Z : κ → ℂ) (γ : κ → ℂ → X) (b : ℝ) (F : X → ℂ) :=
  Rate m (Complex.re ∘ Z ∘ Prod.fst) b (F ∘ uncurry γ)

structure DiscActions (m : Filter (κ × ℂ)) (Z : κ → ℂ) (γ : κ → ℂ → X)
    (v : (X → ℂ) → X → ℂ) (S : Set (X → ℂ)) : Prop where
  stable : ∀ f ∈ S,v f ∈ S
  step : ∀ f ∈ S,DiscStep m Z γ f (v f)
  priced : ∀ f ∈ S,∃ b,OnDisc m Z γ b f

namespace DiscActions
variable (h : DiscActions m Z γ v S) (hf : F ∈ S)

def Minorant (m : Filter (κ × ℂ)) (Z : κ → ℂ) (γ : κ → ℂ → X)
    (v : (X → ℂ) → X → ℂ) (F : X → ℂ) (b : ℝ) :=
  OnDisc m Z γ b F ∧ OnDisc m Z γ b (v F) ∧ OnDisc m Z γ b (v (v F))

theorem Minorant.weaken (h : Minorant m Z γ v F b) (ha : a ≤ b) : Minorant m Z γ v F a :=
  ⟨h.1.weaken ha,h.2.1.weaken ha,h.2.2.weaken ha⟩

include h hf

lemma minorant : ∃ b ≤ 0,Minorant m Z γ v F b := by
  obtain ⟨a,ha⟩ := h.priced _ hf
  obtain ⟨b,hb⟩ := h.priced _ (h.stable _ hf)
  obtain ⟨c,hc⟩ := h.priced _ (h.stable _ (h.stable _ hf))
  refine ⟨min (min 0 a) (min b c),(min_le_left ..).trans (min_le_left ..),?_,?_,?_⟩
  · exact ha.weaken ((min_le_left ..).trans (min_le_right ..))
  · exact hb.weaken ((min_le_right ..).trans (min_le_left ..))
  exact hc.weaken ((min_le_right ..).trans (min_le_right ..))

lemma minorant_zero (hb : ∀ f ∈ S,OnDisc m Z γ 0 f) : Minorant m Z γ v F 0 :=
  ⟨hb _ hf,hb _ (h.stable _ hf),hb _ (h.stable _ (h.stable _ hf))⟩

theorem secant (hb : Minorant m Z γ v F b)
    (ht : Tendsto (insertChord c s) (zone l) m) (hz : Tendsto (U) l atTop) (hs : Rate l (U) a s) :
    (valueGrade hz).Secant a b s (fun x => F (γ x (c x))) (fun x => v F (γ x (c x)))
      (fun x => F (γ x (c x+s x))) := by
  have hd := ((h.step _ hf).step ht hz hs).secant hz hs ((h.step _ (h.stable _ hf)).step ht hz hs)
    (chord_bound ht hb.1) (chord_bound ht hb.2.1) (chord_bound ht hb.2.2)
  simpa only [comp_apply,pathChord,chord,zero_smul,add_zero,one_smul] using hd

end DiscActions
end Hilbert16.Flags.TrialSegment


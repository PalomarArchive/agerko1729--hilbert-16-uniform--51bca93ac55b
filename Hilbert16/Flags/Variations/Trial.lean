module

public import Hilbert16.Flags.Variations.Actions
public import Hilbert16.Flags.PanelTrial

@[expose] public section

/-! Prepared trial functions at positive levels and the paired
analytic functions at the ordinary end. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags
open Implicit Transfer Spectrum TrialSegment
variable {n q : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {D E : Tree n Y (q+1)} {J : Set Y} {P : Panels n Y}
    {v : ℕ → (Point n Y → ℂ) → Point n Y → ℂ}
    {p : Junction n Y}
local notation "X" => Point n Y
local notation "U" => Complex.re ∘ p.phase

namespace Panels

def trialRing (P : Panels n Y) (J : Set Y) : ℕ → Subring (Point n Y → ℂ)
  | 0 => P.ring J 0
  | k+1 => P.fields (k+1)

theorem ring_le_trialRing : P.ring J q ≤ P.trialRing J q := by
  cases q with
  | zero => exact le_rfl
  | succ q => rintro F ⟨D,hD,rfl⟩;exact hD.root

def DiscTrial (P : Panels n Y) (J : Set Y) (q : ℕ)
    (v : ℕ → (Point n Y → ℂ) → Point n Y → ℂ) (p : Junction n Y)
    (m : Filter (p.ι × ℂ)) (γ : p.ι → ℂ → X) :=
  DiscActions m p.phase γ (v q) (P.trialRing J q) ∧
    ∀ f ∈ P.trialRing J q,OnDisc m p.phase γ 0 f

variable {m : Filter (p.ι × ℂ)} {γ : p.ι → ℂ → Point n Y}
    {c s : p.ι → ℂ} {b : ℝ}

def DiscTrial.segment (h : P.DiscTrial J q v p m γ) (ht : Tendsto (insertChord c s) (zone p.l) m)
    (hs : Rate p.l (U) b s) (hi : (fun x => γ x (c x)) =ᶠ[p.l] p.after)
    (ho : {p with after := fun x => γ x (c x+s x)} ∈ P.casesAt q) :
    P.Trial J q v p where
  path := pathChord γ c s
  distance := s
  old := by simpa only [pathChord,comp_apply,chord,one_smul] using ho
  initial := by simpa only [pathChord,comp_apply,chord,zero_smul,add_zero] using hi
  smooth := fun f hf => ((h.1.step f (ring_le_trialRing hf)).step ht p.large hs).smooth
  slow := fun f hf => chord_bound ht (h.2 f (ring_le_trialRing hf))
  defect := fun f hf => ((h.1.step f (ring_le_trialRing hf)).step ht p.large hs).defect

end Panels
end Hilbert16.Flags


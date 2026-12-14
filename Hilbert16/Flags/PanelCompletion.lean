module

public import Hilbert16.Flags.Variations.Trial
public import Hilbert16.Flags.Intrinsic.JunctionRestriction

@[expose] public section

/-! Closing the tests under all junctions on which every
already certified equation has the required transition.
The admissible fields and equations are unchanged. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags
open Transfer Expansion Spectrum Exponent
variable {n q : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {D E : Tree n Y q} {J : Set Y}
local notation "X" => Point n Y
local notation "Ω" => X → ℂ


namespace Panels
variable (P : Panels n Y) (J)
def closure : Panels n Y where
  casesAt k := {j | ∀ D : Tree n Y (k+1),P.Fits J D → j.crosses D}
  fields := P.fields
  scalar := P.scalar

variable {P J} {j k : Junction n Y}
theorem closure_refines (hk : k ∈ P.casesAt q) (hj : j.Refines k) : j ∈ (P.closure J).casesAt q :=
  fun _ hd => hj.crosses (hd.checked.2.1 k hk)

theorem Fits.closure (h : P.Fits J D) : (P.closure J).Fits J D := by
  induction q with
  | zero => exact ⟨h.legal,h.checked⟩
  | succ q ih =>
    exact ⟨h.legal,h.root,fun _ hj => hj D h,fun t => (ih (h.next t)).checked⟩

theorem Fits.unclose (h : (P.closure J).Fits J D) : P.Fits J D := by
  induction q with
  | zero => exact ⟨h.legal,h.checked⟩
  | succ q ih =>
    exact ⟨h.legal,h.root,fun j hj => h.checked.2.1 j (closure_refines hj (.refl j)),fun t => (ih (h.next t)).checked⟩

theorem closure_ring : (P.closure J).ring J q = P.ring J q := by
  ext G
  exact ⟨fun ⟨U,hU,h⟩ => ⟨U,hU.unclose,h⟩,fun ⟨U,hU,h⟩ => ⟨U,hU.closure,h⟩⟩

theorem closure_trialRing : (P.closure J).trialRing J q = P.trialRing J q := by
  cases q with
  | zero => exact closure_ring
  | succ _ => rfl

theorem Differentiates.closure {v : ℕ → (X→ℂ) → (X→ℂ)} {u : (Y→ℂ) → (Y→ℂ)}
    (h : P.Differentiates J v u q) : (P.closure J).Differentiates J v u q := by
  intro D hD
  obtain ⟨E,hE,he⟩ := h _ hD.unclose
  exact ⟨E,hE.closure,he⟩

theorem DiscTrial.closure {v : ℕ → (X→ℂ) → (X→ℂ)} {e : Filter (j.ι × ℂ)} {γ : j.ι → ℂ → X}
    (h : P.DiscTrial J q v j e γ) : (P.closure J).DiscTrial J q v j e γ := by
  unfold DiscTrial;rw [closure_trialRing];exact h

end Panels

end Hilbert16.Flags

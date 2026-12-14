module

public import Hilbert16.Flags.Register

@[expose] public section

/-! Compact control suffices on test families reaching
more than one value inside the analytic domain. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "X" => Point n (ι → ℂ)
local notation "Ω" => Point n (ι → ℂ) → ℂ
namespace Sight
variable {P : L.Sight bg y i} {F : Point n (ι→ℂ) → ℂ} {g : ℂ → ℂ} {S : Set ℂ}

def Inside (P : L.Sight bg y i) (F : Ω) (S : Set ℂ) :=
  ∀ᶠ δ in 𝓝[>] (0:ℝ),∃ K ⊆ S,IsCompact K ∧ ∀ᶠ z in P.region δ,F (P.point z) ∈ K

theorem Tests.operate (h : P.Tests F) (hc : P.Inside F S) (hg : AnalyticOnNhd ℂ g S) :
    P.Tests (g ∘ F) := by
  filter_upwards [P.site,h,hc] with δ h hh ht
  obtain ⟨H,hH⟩ := h
  obtain ⟨R,hs⟩ := hh
  obtain ⟨K,hK,ha,ht⟩ := ht
  obtain ⟨hF,hR⟩ := H.equivalent.mp hs
  let z := Reexpansion.read (fun _ => R.live) (lowerPoint i ∘ P.point)
  have hv : ∀ᶠ t in P.region δ,z t ∈ K := by
    filter_upwards [hH.exacts,hR,ht] with x hx hr ht
    rwa [hr.self_of_nhds _ hx rfl] at ht
  have he : ∀ᶠ x in P.region δ,AnalyticAt ℂ g (z x) := hv.mono fun _ h => hg _ (hK h)
  have hG : H.masks.Formula z (fun _ => g) (fun _ => g) := by
    refine .pure (fun k => ⟨he.mono fun _ he => he.restrictScalars.contDiffAt,fun j _ => ?_⟩) he
    have hC : ContinuousOn (iteratedFDeriv ℝ j g) K := fun a h =>
      (((hg a (hK h)).restrictScalars.contDiffAt (n:=j)).continuousAt_iteratedFDeriv le_rfl).continuousWithinAt
    obtain ⟨C,hC⟩ := ha.exists_bound_of_continuousOn hC
    exact ExpBound.bounded H.masks.large (hv.mono fun _ h => hC _ h)
  let V : RowFormula n Y := ⟨g ∘ R.live,fun a => g ∘ R.frozen a⟩
  exact ⟨V,H.restore (S:=V) (hG.comp hF) (hR.mono fun _ h => h.mono fun _ ht a ha hy => congrArg g (ht a ha hy))⟩

end Sight
end Hilbert16.Flags.Layout

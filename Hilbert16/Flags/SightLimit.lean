module

public import Hilbert16.Flags.Sight

@[expose] public section

/-! The field algebra admits analytic operations at the
limiting value reached by the restricted samples. -/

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
variable {P : L.Sight bg y i} {F : Point n (ι→ℂ) → ℂ} {c : ℂ} {g : ℂ → ℂ}

def Reaches (P : L.Sight bg y i) (F : Ω) (c : ℂ) :=
  ∀ᶠ δ in 𝓝[>] (0:ℝ),Tendsto (F ∘ P.point) (P.region δ) (𝓝 c)

theorem Tests.apply (h : P.Tests F) (hc : P.Reaches F c) (hg : AnalyticAt ℂ g c) :
    P.Tests (g ∘ F) := by
  filter_upwards [P.site,h,hc] with δ h hh ht
  obtain ⟨H,hH⟩ := h
  obtain ⟨S,hs⟩ := hh
  obtain ⟨R,hR⟩ := H.equivalent.mp hs
  let z := Reexpansion.read (fun _ => S.live) (lowerPoint i ∘ P.point)
  have he : F ∘ P.point =ᶠ[P.region δ] z := by
    filter_upwards [hH.exacts,hR] with x hx hr
    exact hr.self_of_nhds _ hx rfl
  have hu := ht.congr' he
  have hG : H.masks.Formula z (fun _ => g) (fun _ => g) :=
    .pure (fun k => ExpJets.at_limit H.masks.large hu hg.restrictScalars.contDiffAt) (hu.eventually hg.eventually_analyticAt)
  let K : RowFormula n Y := ⟨g ∘ S.live,fun a => g ∘ S.frozen a⟩
  refine ⟨K,H.restore (S:=K) (hG.comp R) ?_⟩
  exact hR.mono fun _ h => h.mono fun _ ht a ha hy => congrArg g (ht a ha hy)

theorem Tests.inverse (h : P.Tests F) (hc : P.Reaches F c) (hn : c ≠ 0) :
    P.Tests F⁻¹ :=
  h.apply hc (analyticAt_id.inv hn)

end Sight
end Hilbert16.Flags.Layout

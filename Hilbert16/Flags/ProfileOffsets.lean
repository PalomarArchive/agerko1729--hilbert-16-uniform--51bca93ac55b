module

public import Hilbert16.Flags.ProfileRows

@[expose] public section

/-! Differentiating a path of latent scalar displacements
keeps its velocity in the same finite-dimensional space. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "X" => Point n (ι → ℂ)
local notation "Ω" => Point n (ι → ℂ) → ℂ

namespace Profile

omit [Fintype ι] in
theorem offset_subspace (P : Profile n ι) : ∃ S : Submodule ℂ Y,(S : Set Y) = P.offsets := by
  induction P with
  | empty => exact ⟨⊥,rfl⟩
  | step P v D ih =>
    obtain ⟨S,h⟩ := ih
    refine ⟨S ⊔ Submodule.span ℂ {v},?_⟩
    ext x
    change x ∈ S ⊔ Submodule.span ℂ {v} ↔ ∃ c : ℂ,x-c • v ∈ P.offsets
    rw [Submodule.mem_sup,← h]
    constructor
    · rintro ⟨w,hw,z,hz,rfl⟩
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
      exact ⟨c,by rwa [add_sub_cancel_right]⟩
    rintro ⟨c,hc⟩
    exact ⟨_,hc,_,Submodule.mem_span_singleton.mpr ⟨c,rfl⟩,sub_add_cancel ..⟩

theorem deriv_offset {P : Profile n ι} {F : ℝ → ι → ℂ} {a : ℝ} {w : ι → ℂ}
    (h : HasDerivAt F w a) (hm : ∀ᶠ x in 𝓝 a,F x ∈ P.offsets) : w ∈ P.offsets := by
  obtain ⟨S,hs⟩ := P.offset_subspace
  rw [← hs] at hm ⊢
  refine S.closed_of_finiteDimensional.mem_of_tendsto h.tendsto_slope ?_
  filter_upwards [hm.filter_mono nhdsWithin_le_nhds] with x hx
  rw [slope_def_module]
  exact (S.restrictScalars ℝ).smul_mem _ (S.sub_mem hx hm.self_of_nhds)

end Profile
end Hilbert16.Flags.Layout

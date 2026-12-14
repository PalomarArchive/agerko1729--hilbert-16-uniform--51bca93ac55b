module

public import Hilbert16.Flags.ProfileOffsets

@[expose] public section

/-! A bounded linear functional splits off the last scalar
from every admissible displacement, even for redundant directions. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "X" => Point n (ι → ℂ)
local notation "Ω" => Point n (ι → ℂ) → ℂ
open scoped Classical
namespace Profile
variable {P : Profile n ι} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
    {q : ℕ} {u : Point n (ι→ℂ)} {b : ι→ℂ} {s : Point n (ι→ℂ) → (ι→ℂ)}


omit [Fintype ι] in
theorem offset_zero (P : Profile n ι) : 0 ∈ P.offsets := by
  obtain ⟨S,hs⟩ := P.offset_subspace
  rw [← hs];exact S.zero_mem

omit [Fintype ι] in
theorem offset_add {a b : ι→ℂ} (ha : a ∈ P.offsets) (hb : b ∈ P.offsets) : a+b ∈ P.offsets := by
  obtain ⟨S,hs⟩ := P.offset_subspace
  rw [← hs] at ha hb ⊢;exact S.add_mem ha hb

omit [Fintype ι] in
theorem offset_sub {a b : ι→ℂ} (ha : a ∈ P.offsets) (hb : b ∈ P.offsets) : a-b ∈ P.offsets := by
  obtain ⟨S,hs⟩ := P.offset_subspace
  rw [← hs] at ha hb ⊢;exact S.sub_mem ha hb

theorem offset_split (P : Profile n ι) (v : ι→ℂ) (D : Tree n (ι→ℂ) (n+1)) :
    ∃ A : Y →L[ℂ] ℂ,∀ w ∈ (P.step v D).offsets,w-A w • v ∈ P.offsets := by
  obtain ⟨S,hS⟩ := P.offset_subspace
  by_cases hv : v ∈ S
  · refine ⟨0,fun w ⟨a,ha⟩ => ?_⟩
    rw [← hS] at ha ⊢
    simpa using S.add_mem ha (S.smul_mem a hv)
  have he : S.mkQ v ≠ 0 := by
    rwa [ne_eq,← LinearMap.mem_ker,Submodule.ker_mkQ]
  obtain ⟨F,hF⟩ := Module.Projective.exists_dual_eq_one ℂ he
  let A := (F.comp S.mkQ).toContinuousLinearMap
  refine ⟨A,fun w ⟨a,ha⟩ => ?_⟩
  have hu : S.mkQ (w-a • v) = 0 := by
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ];rw [← hS] at ha;exact ha
  have hh : A w = a := by
    have ht := congrArg F hu
    rw [map_sub,map_smul,map_sub,map_smul,hF,smul_eq_mul,mul_one,map_zero,sub_eq_zero] at ht
    exact ht
  rwa [hh]

end Profile
end Hilbert16.Flags.Layout

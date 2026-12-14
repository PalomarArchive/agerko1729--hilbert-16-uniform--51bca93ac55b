module

public import Hilbert16.Flags.Intrinsic.MirrorTrace

@[expose] public section

/-! At a moving junction the source filter need not itself
be symmetric. Its reflected image is another permitted
sampling of the same adjacent levels. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Deck.SampleSet
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
  (P : SampleSet L bg y) {i : Fin (n+1)}
attribute [local irreducible] sampleBorder
local notation "D" => P.D

def Reflects := ∀ᶠ δ in 𝓝[>] (0:ℝ),P.base ∘ reflectArg =ᶠ[P.D.active bg P.B 0 P.A P.p δ] star ∘ P.base

variable {P} [l.NeBot] {s : Filter (P.β × ℂ)}
  (h : ∀ δ>(0:ℝ),s ≤ P.D.overlap bg P.B i P.A P.p δ)
  (hs : Tendsto (re ∘ coord i ∘ P.D.raw bg i) s atTop)
local notation "t" => map reflectArg s

omit [l.NeBot] in
include h in
lemma mapped_overlap : ∀ δ>(0:ℝ),t ≤ P.D.overlap bg P.B i P.A P.p δ :=
  fun δ hδ => (P.H.reflect_overlap i δ).mono_left (h δ hδ)

include h in
lemma mapped_raw : P.D.raw bg i ∘ reflectArg =ᶠ[s] star ∘ P.D.raw bg i := by
  obtain ⟨δ,hδ,hg⟩ := ((TestPath.small_parameters one_pos).and (P.H.reflect_raw i)).exists
  exact hg.filter_mono ((h δ hδ.1).trans inf_le_left)

include h hs in
lemma mapped_rises : Tendsto (re ∘ coord i ∘ P.D.raw bg i) t atTop :=
  tendsto_map'_iff.mpr (hs.congr' ((mapped_raw h).symm.fun_comp (re ∘ coord i)))

include h in
lemma Reflects.mapped_prev (hr : P.Reflects) :
    P.D.previous bg P.base i ∘ reflectArg =ᶠ[s] star ∘ P.D.previous bg P.base i := by
  unfold previous
  split
  · subst i
    obtain ⟨δ,hδ,hg⟩ := ((TestPath.small_parameters one_pos).and hr).exists
    exact hg.filter_mono ((h δ hδ.1).trans inf_le_left)
  obtain ⟨δ,hδ,hg⟩ := ((TestPath.small_parameters one_pos).and (P.H.reflect_raw (prev i))).exists
  exact hg.filter_mono ((h δ hδ.1).trans inf_le_right)

lemma Reflects.mapped_junction (hr : P.Reflects) :
    (P.D.junction bg P.base i s hs).MapsReflection (P.D.junction bg P.base i t (mapped_rises h hs)) reflectArg :=
  ⟨tendsto_map,mapped_raw h,hr.mapped_prev h,(mapped_raw h).fun_comp (coord i)⟩

theorem Reflects.copies (hr : P.Reflects) :
    (P.trace i s hs).Copies (P.trace i t (mapped_rises h hs)) := ⟨reflectArg,hr.mapped_junction h hs,.rfl⟩

theorem Reflects.inward (hr : P.Reflects) {j : Junction n (ι→ℂ)} (hj : j ∈ P.joints q) :
    ∃ g ∈ P.joints q,j.reflect.Refines g := by
  obtain ⟨i,rfl,s,hs,h,rfl⟩ := hj
  have he := hr.mapped_junction h.1 hs
  have hu := ((sampleBorder_reflect P.H.symmetry i false).comp h.2).congr' (mapped_raw h.1).symm
  exact ⟨_,⟨i,rfl,_,_,⟨mapped_overlap h.1,tendsto_map'_iff.mpr hu⟩,rfl⟩,he.refines⟩

end Hilbert16.Flags.Layout.Deck.SampleSet

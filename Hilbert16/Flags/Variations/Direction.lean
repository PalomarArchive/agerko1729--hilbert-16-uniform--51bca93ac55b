module

public import Hilbert16.Flags.ProfileOffsets
public import Hilbert16.Flags.Variations.Sliding

@[expose] public section

/-! A correction in the span of the latent scalar directions
has all its real directional derivatives in the same span. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Profile
open Transfer Response
variable {E ι κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    {n : ℕ} {P : Profile n ι} {F : E → ι → ℂ} {a : E}
    {A : E →L[ℝ] (ι → ℂ)} {y v : ι → ℂ} {d c z : ℂ}

theorem direction_offset (h : HasFDerivAt F A a) (hm : ∀ᶠ x in 𝓝 a,F x ∈ P.offsets)
    (w : E) : A w ∈ P.offsets := by
  let g := fun t : ℝ => a+t • w
  have hg : HasDerivAt g w 0 := by
    simpa [g] using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add a
  have hz : g 0 = a := by simp [g]
  exact deriv_offset (h.comp_hasDerivAt_of_eq 0 hg hz.symm)
    ((hz ▸ hg.continuousAt.tendsto).eventually hm)

theorem shift_offset {G : ℂ → ι → ℂ} (hg : DifferentiableAt ℝ G z)
    (hm : ∀ᶠ t in 𝓝 z,G t - (y + (t-c) • v) ∈ P.offsets)
    (d : ℂ) : fderiv ℝ G z d - d • v ∈ P.offsets := by
  have hd := (((hasFDerivAt_id (𝕜:=ℝ) z).sub_const c).smul_const v).const_add y
  exact direction_offset (hg.hasFDerivAt.sub hd) hm d

theorem velocity_offset {l : Filter (κ × ℂ)} {γ : κ → ℂ → Point n (ι → ℂ)}
    (hg : ∀ᶠ x in l,DifferentiableAt ℝ (Prod.snd ∘ γ x.1) x.2)
    (hm : ∀ᶠ x in l,∃ y c,∀ᶠ t in 𝓝 x.2,(γ x.1 t).2 - (y + (t-c) • v) ∈ P.offsets) :
    ∀ᶠ x in l,∀ d,Response.velocity γ d x - d • v ∈ P.offsets := by
  filter_upwards [hg,hm] with x hg hm
  obtain ⟨_,_,hm⟩ := hm
  exact shift_offset hg hm

end Hilbert16.Flags.Layout.Profile



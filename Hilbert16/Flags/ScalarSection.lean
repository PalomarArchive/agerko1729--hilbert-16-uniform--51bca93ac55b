module

public import Hilbert16.Flags.ScalarFibres

@[expose] public section

/-! Only the slope of the zero child needs a limit. Its
reciprocal is then an admissible scalar for the jump. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Spectrum
open Exponent TrialSegment
variable {R T : Type*} [CommRing R] [CommRing T] (S : Spectrum 1)

open Transfer Implicit
variable {ι W : Type} {l : Filter ι} {Z : ι → ℂ} (hz : Tendsto (Complex.re ∘ Z) l atTop)
    (x : ι → W) (c p : W → ℂ)

variable {S x c p} {Q : Family W} {F : ι → ℂ} {D : Support}
variable (h : S.Source (l := l) (Z := Z) x c p D Q F)
include h hz

theorem Source.solve (hf : ∀ a, Rate l (Complex.re ∘ Z) a F)
    (hc : ∀ a, Rate l (Complex.re ∘ Z) a (rowValues x c Q 0))
    {J : ℂ} (hJ : J ≠ 0) (hs : Tendsto (uncurry (segment x c p Q 0 1)) (zone l) (𝓝 J)) :
    S.BandSolve hz (pullAt x) (delta x c p) F D (rowValues x p Q) (familyArray c Q) (reciprocal c Q) := by
  let g := fun i => Q 0 1 (x i) (c (x i))
  have ht : Tendsto g l (𝓝 J) := (hs.comp (tendsto_section (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩))).congr'
    (.of_forall fun i => by simp [g,segment,rows,fibres,chord])
  have h₀ : (0:ℝ) ∈ S.realSupport.set := S.mem_realSupport.mpr (by simp)
  refine ⟨h.bands hz, fun a => ⟨hf a, ?_⟩, fun a => ?_, ?_, (h.tracks 0 h₀).data hz,J,hJ,hs⟩
  · exact (hc a).congr (.of_forall fun i => by simp [familyArray,pullAt,rowValues])
  · refine Rate.zero ?_
    filter_upwards [ht.eventually_ne hJ] with i hi
    change 1 - (g i)⁻¹ * (Q _ 1 (x i) (c (x i)) / (Nat.factorial 1:ℂ)) = 0
    simp [g] at hi
    simp [g,hi]
  exact Rate.bounded hz ((ht.inv₀ hJ).norm.eventually_le_const (lt_add_one ‖J⁻¹‖))


end Hilbert16.Flags.Spectrum

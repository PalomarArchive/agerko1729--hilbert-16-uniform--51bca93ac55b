module

public import Hilbert16.Insertion.SignedWidth

@[expose] public section

/-! Transport of a first-order record under germ equality, including the inverse estimate. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion
open Elimination Box
variable {B D : Chart} {R S : B.box.Change D.box} {L : HitFloor}

theorem Conditioned.germ {B D : Box} {R S : B.Change D} (h : Conditioned R L)
    (hi : S.σ = R.σ) (hf : ∀ z, (S.map z).1 = (R.map z).1) (he : S.map =ᶠ[D.nearby] R.map) :
    Conditioned S L := by
  have hk : ∀ᶠ q in D.ranges, S.map =ᶠ[𝓝 q] R.map := eventually_bind.mp he
  obtain ⟨A,hA⟩ := h.free
  refine ⟨h.rank_eq,h.goes.congr' (he.symm.filter_mono D.ranges_le_nearby),⟨A,fun z => (hf z).trans (hA z)⟩,
    (h.analytic.and hk).mono fun _ hx => hx.1.congr hx.2.symm,h.forward.germ hk,?_⟩
  have hu : L.pull S.inc.tendsto_atTop = L.pull R.inc.tendsto_atTop := by simp only [Floor.pull,hi]
  rw [hu]
  exact h.inverse.congr ((D.hits.eventually hk).mono fun _ he => he.fderiv_eq.symm) .rfl

theorem compatible_germ (h : B.Compatible D R) (he : S.map =ᶠ[D.box.nearby] R.map) : B.Compatible D S :=
  fun a => (h a).congr (((D.box.slice_limit _).eventually (he.filter_mono D.box.ranges_le_nearby)).mono
    fun _ hh => congrArg (B.W.monomial a) hh.symm)

namespace GraphRules
variable {K : GraphRules}

theorem Signed.germ (h : K.WidthRules) {f g : D.Scalar} (hf : K.Signed D f) (he : f =ᶠ[D.box.nearby] g) :
    K.Signed D g := by
  cases hf with
  | intro G hg hk => exact .intro G hg (h.germ hk he)

theorem WidthRules.valid_germ (W : K.WidthRules) {F : B.Scalar} (h : (K.records Conditioned.records).Valid B D R F)
    (hi : S.σ = R.σ) (hf : ∀ z, (S.map z).1 = (R.map z).1) (he : S.map =ᶠ[D.box.nearby] R.map) :
    (K.records Conditioned.records).Valid B D S F := by
  refine ⟨compatible_germ h.1 he,fun L hv => ?_⟩
  obtain ⟨hu,hs⟩ := h.2 L hv
  exact ⟨Conditioned.germ hu hi hf he,fun {f} hg => Signed.germ W (hs hg) (he.symm.fun_comp f)⟩

end GraphRules
end Hilbert16.Insertion

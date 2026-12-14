module

public import Hilbert16.Flags.Freezing.Average
public import Hilbert16.Interior.SectorCentre
public import Hilbert16.Flags.SideAverage

@[expose] public section

/-! # Averaging intermediate rows over a passive compact parameter -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical

namespace Canvas
open Function Transfer.CompactJet
variable (P : L.Canvas bg J) {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (S : Set X) {q : ℕ} {hq : q ≤ n+1}

def over : L.Canvas (fun i => bg i ∘ Prod.fst) (J ×ˢ S) :=
  ⟨P.SafeBook,P.safeBook,P.positive⟩

variable {S} [CompactSpace S] [Nonempty S] (M : C(S,ℂ) →L[ℂ] ℂ)
    {D : Tree n (Y × X) q} {W : Point n (Y × X) → ℂ} {g : Y × X → ℂ} {o : Prop}
    [NormedSpace ℝ X] [NormedSpace ℝ Y] [CompleteSpace Y] [IsScalarTower ℝ ℂ Y]

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] [CompleteSpace Y] [IsScalarTower ℝ ℂ Y] in
lemma parent_average (h : L.SideNext (fun i => bg i ∘ Prod.fst) (J ×ˢ S) W q) :
    L.SideNext bg J (Tree.meanRow M W) q := by
  have hs : IsCompact S := isCompact_iff_compactSpace.mpr inferInstance
  have : (𝓟 S).NeBot := principal_neBot_iff.mpr (nonempty_subtype.mp inferInstance)
  intro k K hK hc d hd
  obtain ⟨C,j,hC⟩ := h k _ (Set.prod_mono hK Subset.rfl) (hc.prod hs) d hd
  refine ⟨‖M‖+C,j,?_⟩
  filter_upwards [hC] with A hC β m _ B U p T ord V hi
  have hv := hC _ (hi.wide S hs)
  filter_upwards [T.wide_flank S hv] with x hx
  change ‖M (CompactJet.pool S _)‖ ≤ Real.exp (‖M‖+C - -d*T.re (top k) x)
  rw [add_sub_assoc,Real.exp_add]
  apply mean_norm M (Real.exp_pos _).le
  intro t
  unfold CompactJet.pool ODE.substitute
  split
  · exact hx t t.property
  simp only [ContinuousMap.zero_apply,norm_zero]; positivity

variable {P}
theorem Works.average (h : (P.over S).Works W D hq) :
    P.Works (Tree.meanRow M W) (Tree.average M D) hq := by
  have hs : IsCompact S := isCompact_iff_compactSpace.mpr inferInstance
  have : (𝓟 S).NeBot := principal_neBot_iff.mpr (nonempty_subtype.mp inferInstance)
  refine ⟨?_,h.legal.average M,h.side.average M h.legal (P.safeBook.mono h.joint),?_,?_,?_,
    fun k hs => (h.freezing k hs).average M⟩
  · intro x hx
    rw [Tree.average_root]
    exact congrArg (mean M) (funext fun t => h.value (x:=(x.1,x.2,t)) hx)
  · rw [Tree.average_root]
    exact parent_average M h.parent
  · intro A hA β m _ B U p T ord K hi
    have hw := hi.wide S hs
    exact T.fits_average M (h.legal.restrict hw.subset) hi.band (h.joint _ hA _ hw) (h.fits _ hA _ hw)
  intro A hA β m _ B U p T ord K hi
  exact T.joint_average M (h.joint _ hA _ (hi.wide S hs))

theorem Supports.average (h : (P.over S).Supports W hq o g) :
    P.Supports (Tree.meanRow M W) hq o (fun y => mean M (fun t => g (y,t))) := by
  have hs : IsCompact S := isCompact_iff_compactSpace.mpr inferInstance
  have : (𝓟 S).NeBot := principal_neBot_iff.mpr (nonempty_subtype.mp inferInstance)
  obtain ⟨D,h,hc⟩ := h
  refine ⟨_,h.average M,fun ho => ?_⟩
  have he := hc ho
  refine ⟨he.clean.average M,funext fun y => by rw [Tree.average_center,he.eq],?_⟩
  intro A hA β m _ B U p T ord K hi
  have hw := hi.wide S hs
  exact T.concentrates_average M (h.legal.restrict hw.subset) (h.joint _ hA _ hw) (he.limit _ hA _ hw)

end Canvas
end Hilbert16.Flags.Layout

module

public import Hilbert16.Flags.Freezing.Pull
public import Hilbert16.Interior.SectorAverage
public import Hilbert16.Interior.SectorSplice

@[expose] public section

/-! # Chart changes for intermediate coefficient trees -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace Canvas
open Function
variable (P : L.Canvas bg J) {X : Type} (e : X → Y) (S : Set X) {q : ℕ} {hq : q ≤ n+1}

def pull : L.Canvas (fun i => bg i ∘ e) S := ⟨P.SafeBook,P.safeBook,P.positive⟩

variable {P S e} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X]
    [NormedSpace ℝ Y] [CompleteSpace Y] [IsScalarTower ℝ ℂ Y]
    {D : Tree n Y q} {W : Point n Y → ℂ} {g : Y → ℂ} {o : Prop}

theorem Works.pull (h : P.Works W D hq) (he : AnalyticOnNhd ℂ e S) (hm : MapsTo e S J) :
    (P.pull e S).Works (W ∘ Prod.map id e) (Tree.mapOrd e D) hq := by
  refine ⟨?_,h.legal.mapOrd he hm,h.side.mapOrd he hm,?_,?_,?_,
    fun M hs => (h.freezing M hs).mapOrd he hm⟩
  · rw [Tree.mapOrd_root]
    exact fun x hx => h.value (x:=(x.1,e x.2)) hx
  · rw [Tree.mapOrd_root]
    intro k U hu hc d hd
    obtain ⟨C,hC⟩ := h.parent k _ (image_subset_iff.mpr fun _ hx => hm (hu hx))
      (hc.image_of_continuousOn (he.continuousOn.mono hu)) d hd
    exact ⟨C,(side_pull (he.mono hu) (mapsTo_image _ _)).eventually hC⟩
  · intro A hs β m _ B U p T ord K hi
    exact T.fits_mapOrd (h.fits A hs _ (hi.compose he hm))
  intro A hs β m _ B U p T ord K hi
  exact T.joint_mapOrd hi.band (he.mono hi.subset) (h.joint A hs _ (hi.compose he hm))

theorem Supports.pull (h : P.Supports W hq o g) (he : AnalyticOnNhd ℂ e S) (hm : MapsTo e S J) :
    (P.pull e S).Supports (W ∘ Prod.map id e) hq o (g ∘ e) := by
  obtain ⟨D,h,hc⟩ := h
  refine ⟨_,h.pull he hm,fun ho => ?_⟩
  have hh := hc ho
  refine ⟨hh.clean.mapOrd e,?_,?_⟩
  · funext x
    simp only [Tree.mapOrd_center,hh.eq,comp_apply]
  intro A hs β m _ B U p T ord K hi
  exact T.concentrates_mapOrd (he.mono hi.subset) (hh.limit A hs _ (hi.compose he hm))

theorem Supports.over (h : P.Supports W hq o g) (S : Set X) :
    (P.over S).Supports (W ∘ Prod.map id Prod.fst) hq o (g ∘ Prod.fst) :=
  h.pull (fun _ _ => analyticAt_fst) fun _ hy => hy.1

end Canvas
end Hilbert16.Flags.Layout

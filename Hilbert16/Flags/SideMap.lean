module

public import Hilbert16.Flags.SideOperation

@[expose] public section

/-! Stability of moving-side transitions under analytic pullback. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type*} {X Y : Type} {l : Filter α} {f : Frame α} {n q : ℕ} {L : Layout f l n}
  {bg : Fin (n+1) → Y → ℂ} {J : Set X} {K : Set Y} {i : Fin (n+1)} {g : X → Y}

lemma sideTail_mapOrd (D : Tree n Y (q+1)) (d : ℝ) :
    sideTail i (Tree.mapOrd g D) d = sideTail i D d ∘ Prod.map id g := by
  cases D
  funext x
  simp only [sideTail,Tree.mapOrd,Tree.support,Tree.next,sidePiece,Pi.sub_apply,Finset.sum_apply,Pi.mul_apply,
    Tree.mapOrd_root,Function.comp_apply]
  rfl

variable [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]

lemma side_pull (hg : AnalyticOnNhd ℂ g J) (hm : MapsTo g J K) :
    Tendsto (Prod.map id g) (L.sideFilter (fun i => bg i ∘ g) J i) (L.sideFilter bg K i) := by
  rintro s ⟨k,hs⟩
  refine ⟨k,?_⟩
  filter_upwards [hs] with A ha β m _ B U p T ord W hi
  exact ha T (hi.compose hg hm)

lemma SideFit.mapOrd {D : Tree n Y (q+1)} (hd : L.SideFit bg K D i)
    (hg : AnalyticOnNhd ℂ g J) (hm : MapsTo g J K) : L.SideFit (fun i => bg i ∘ g) J (Tree.mapOrd g D) i := by
  refine make fun d => ?_
  rw [sideTail_mapOrd]
  obtain ⟨C,hC⟩ := hd.transition d
  exact ⟨C,(side_pull hg hm).eventually hC⟩

theorem SideTree.mapOrd {D : Tree n Y q} {h : q ≤ n+1} (hd : L.SideTree bg K D h)
    (hg : AnalyticOnNhd ℂ g J) (hm : MapsTo g J K) :
    L.SideTree (fun i => bg i ∘ g) J (Tree.mapOrd g D) h := by
  induction D with
  | pair => trivial
  | step V I H ih =>
    refine ⟨fun U hu hc => ?_,fun t => ih t (hd.2 t)⟩
    exact (hd.1 _ (image_subset_iff.mpr fun _ hx => hm (hu hx))
      (hc.image_of_continuousOn (hg.continuousOn.mono hu))).mapOrd (hg.mono hu) (mapsTo_image _ _)

end Hilbert16.Flags.Layout

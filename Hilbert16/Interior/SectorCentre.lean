module

public import Hilbert16.Flags.Freezing.Analytic
public import Hilbert16.Interior.SectorGenerated
public import Hilbert16.Interior.SectorJoin
public import Hilbert16.Flags.SideOperation

@[expose] public section

/-! # Centres and analytic operations on rows of intermediate depth -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace Canvas
variable {r i : Fin (n+1)} (P : L.Canvas bg J)
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}
open Moving
variable [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] {q : ℕ} {hq : q ≤ n+1}
  {W Z : Point n Y → ℂ} {D E : Tree n Y q} {g : Y → ℂ}
  {o : Prop} {s : ℝ}


abbrev Normal (W : Point n Y → ℂ) (h : q ≤ n+1) (g : Y → ℂ) := P.Supports W h True g

variable {P}
omit [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] in
theorem Centered.parent (hh : P.Centered D hq g) (hl : D.Legal J) : L.SideNext bg J D.root q := by
  intro h K hk hc
  have ha : AnalyticOnNhd ℂ D.centerValue J := by rw [Tree.center_array]; exact hl.analytic_array _
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn (ha.continuousOn.mono hk)
  have he : ∀ᶠ w in L.sideFilter bg K (top h), ‖D.root w‖ ≤ M+1 := by
    cases q with
    | zero =>
      filter_upwards [L.side_mem bg K (top h)] with w hw
      have hr : D.root w = D.centerValue w.2 := congrFun (Tree.feed_tip (fun _ : Unit => D) (fun _ => hh.clean) w) ()
      rw [hr]
      exact (hM _ hw).trans (le_add_of_nonneg_right zero_le_one)
    | succ q =>
      refine ⟨0,?_⟩
      filter_upwards [P.safeBook] with A hs β m _ B U p T ord W hi
      let j := top h
      have hj : j ≠ 0 := by intro e; have hv := congrArg Fin.val e; simp [j,top] at hv
      have hW := (hi.band.higher (Fin.zero_le j)).mem.filter_mono (T.flank_le j 0)
      refine eventually_compact hi.band.compact hW fun k hk' y hy ho => ?_
      have hp := hk'.trans ((T.flank_rim hj 0).trans (T.rim_annulus j 0))
      have hv := (hh.limit A hs T (hi.mono hk)).1 hp y hy ho
      exact hv.norm.eventually_le_const ((hM _ (hi.subset hy)).trans_lt (lt_add_one M))
  exact .bounded he ((L.side_large bg K (top h) le_rfl).eventually_ge_atTop 0)

variable {I : Type} [Fintype I] {D' : I → Tree n Y q} {G : Y → I → ℂ} {F : (I → ℂ) → ℂ}
    {W' : Point n Y → I → ℂ}

omit [IsScalarTower ℝ ℂ Y] in
theorem Normal.operation (h : ∀ j, P.Normal (fun x => W' x j) hq (fun y => G y j))
    (hf : ∀ y ∈ J, AnalyticAt ℂ F (G y)) : P.Normal (F ∘ W') hq (F ∘ G) := by
  choose D hD hC using h
  have hc j := hC j trivial
  have he : Tree.tipFeed D = G := by
    funext y; rw [Tree.center_feed]; funext j; rw [(hc j).eq]
  let S := {u | AnalyticAt ℂ F u}
  have hs : IsOpen S := isOpen_analyticAt ℂ F
  have ht : MapsTo (Tree.tipFeed D) J S := he.symm ▸ hf
  have ha : AnalyticOnNhd ℂ F S := fun _ h => h
  have hd := fun j => (hc j).clean
  have hl := fun j => (hD j).legal
  have hg A (h : P.SafeBook A) : ∀ j,L.ConcentratesAll A bg J (D j) hq := fun j => (hc j).limit A h
  have hk A (h : P.SafeBook A) : L.CompactAll A bg J S D hq := ConcentratesAll.compact (hg A h) hl ht hs
  let E := Tree.operation D hd F
  have hE : E.Legal J := Tree.legal_operation D hd F hl ht ha
  have hF : P.Centered E hq (F ∘ G) :=
    ⟨Tree.operation_clean D hd F,(Tree.center_operation _ _ _).trans (by rw [he]),
      fun A h => ConcentratesAll.operation (hg A h) _ (fun y hy => (ha _ (ht hy)).continuousAt)⟩
  refine ⟨E,⟨?_,hE,?_,hF.parent hE,?_,?_,
    fun M hh => FreezingOnTree.operation hd (fun j => (hD j).freezing M hh) (fun A h => hk A (hh A h)) ha⟩,fun _ => hF⟩
  · intro x hx
    rw [show E.root = F ∘ Tree.feed D from Tree.operation_root D hd F]
    exact congrArg F (funext fun j => (hD j).value hx)
  · exact SideTree.operation hl hd (fun j => (hD j).side) ht (side_feed hd hl (P.safeBook.mono hg) ht hs) ha
  · intro A h β m _ B U p T ord K hi
    exact T.fits_operation hi.subset hi.band hl hd (fun j => (hD j).fits _ h T hi) ht (hk A h T hi) ha
  intro A h β m _ B U p T ord K hi
  exact T.joint_operation hd (fun j => (hD j).joint A h T hi) (hk A h T hi) ha

end Canvas
end Hilbert16.Flags.Layout

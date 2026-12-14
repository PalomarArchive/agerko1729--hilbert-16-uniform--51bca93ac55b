module

public import Hilbert16.Flags.Development

@[expose] public section

/-! Analytic operations on normalized signed presentations.
Compactness is imposed only on the ordinary neighborhood. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type*} {I Y : Type} [Fintype I] {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {D : I → Tree n Y (n+1)}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] {bg : Fin (n+1) → Y → ℂ} {J : Set Y}

lemma common_delay {H : I → ℕ → ℝ → Prop}
    (hm : ∀ i j k A, j ≤ k → H i j A → H i k A) (h : ∀ i, ∃ k, ∀ᶠ A in atTop, H i k A) :
    ∃ k, ∀ᶠ A in atTop, ∀ i, H i k A := by
  choose k hk using h
  refine ⟨Finset.univ.sup k,?_⟩
  filter_upwards [eventually_all.mpr hk] with A ha i
  exact hm _ _ _ _ (Finset.le_sup (Finset.mem_univ i)) (ha i)

omit [NormedSpace ℝ Y] in
lemma LimitAll.later {d k : ℕ} {A : ℝ} {E : Tree n Y (n+1)}
    (h : L.LimitAll k A bg J E le_rfl) (he : k ≤ d) : L.LimitAll d A bg J E le_rfl :=
  fun T _ _ hi => (h T hi).later he

theorem Development.recovers {E : Tree n Y (n+1)} (hd : L.Development bg J E) (he : E.Clean) (hj : IsCompact J) :
    ∃ k, ∀ᶠ A in atTop, L.LimitAll k A bg J E le_rfl := by
  obtain ⟨_,hh⟩ := he.first_zero hd.legal
  exact hd.tree.recovery hd.side hh.cleared hj

theorem Development.operation [DecidableEq I] {F : (I → ℂ) → ℂ} (hd : ∀ i, L.Development bg J (D i))
    (he : ∀ i, (D i).Clean) (hj : IsCompact J) (hf : ∀ y ∈ J, AnalyticAt ℂ F (Tree.tipFeed D y)) :
    L.Development bg J (Tree.operation D he F) := by
  let S := {z | AnalyticAt ℂ F z}
  have hS : IsOpen S := isOpen_analyticAt ℂ F
  have ht : MapsTo (Tree.tipFeed D) J S := hf
  have ha : AnalyticOnNhd ℂ F S := fun _ h => h
  have hl := fun i => (hd i).legal
  obtain ⟨d,hs⟩ := common_delay (H := fun i k A => L.LimitAll k A bg J (D i) le_rfl)
    (fun _ _ _ _ hu h => LimitAll.later h hu) (fun i => (hd i).recovers (he i) hj)
  obtain ⟨k,hk⟩ := common_delay (H := fun i k A => L.Develops k A bg J (D i))
    (fun _ _ _ _ hu h => Develops.later h hu) (fun i => (hd i).tests)
  refine ⟨Tree.legal_operation _ _ _ hl ht ha, SideTree.operation hl he (fun i => (hd i).side) ht
    (active_side_feed he hl hs ht hS) ha,max k d,?_⟩
  filter_upwards [hs,hk] with A hs hk β m _ B U p T ord K hi
  let R := T.delay (max k d)
  have hc (i) : R.ActiveLimit ord 0 (D i) le_rfl :=
    Moving.activeLimit_delay.mpr ((hs i T hi).later (le_max_right k d))
  have hv (i) : R.Developed ord (D i) := Develops.later (hk i) (le_max_left k d) T hi
  have hb := (hi.delay (max k d)).band
  have he' := Moving.active_feed hi.subset hb hl hc ht hS
  refine ⟨R.near_operation hi.subset hb hl he (fun i => (hv i).fits) ht he' ha,
    R.active_joint_operation he (fun i => (hv i).joint) he' ha,?_⟩
  obtain ⟨V,hV,_,hδ⟩ := he'.1
  obtain ⟨δ,hδ⟩ := hδ.exists
  change ∀ᶠ x in R.points 0 (R.active (Fin.last n) δ), _ at hδ
  rw [R.active_last] at hδ
  rw [Tree.operation_root]
  filter_upwards [hδ,eventually_all.mpr (fun i => (hv i).hol)] with x hx hn
  exact (ha _ (hV hx)).comp_of_eq (AnalyticAt.pi hn) rfl

end Hilbert16.Flags.Layout

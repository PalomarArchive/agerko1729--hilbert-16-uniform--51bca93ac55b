module

public import Hilbert16.Flags.NearAverage

@[expose] public section

/-! Closure of the signed presentation under compact
complex-linear averages with admissible perturbations. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer CompactJet
variable {α : Type*} {X Y : Type} {l : Filter α} {f : Frame α} {n q : ℕ} {L : Layout f l n}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X]
  {bg : Fin (n+1) → Y → ℂ} {J : Set Y} {S : Set X} [CompactSpace S] [Nonempty S] (M : C(S,ℂ) →L[ℂ] ℂ)
  {D : Tree n (Y × X) q} {h : q ≤ n+1} {d : ℕ}

theorem SideTree.active_average (hl : D.Legal (J ×ˢ S)) (hd : L.SideTree (fun i => bg i ∘ Prod.fst) (J ×ˢ S) D h)
    (hv : ∀ᶠ A in atTop, ∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ} (T : L.Moving m A B U p)
      {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord →
        ((T.delay d).wide S).ActiveJointRows (Moving.pairOrd ord) D h) :
    L.SideTree bg J (Tree.average M D) h := by
  have hs : IsCompact S := isCompact_iff_compactSpace.mpr inferInstance
  have : (𝓟 S).NeBot := principal_neBot_iff.mpr (nonempty_subtype.mp inferInstance)
  induction D with
  | pair => trivial
  | step V I H ih =>
    refine ⟨fun K hk hc => SideFit.make fun r => ?_,fun t => ih t (hl.2 t) (hd.2 t) ?_⟩
    swap
    · filter_upwards [hv] with A hv β m _ B U p T ord W hi
      exact (hv T hi).2 t
    let i := top h
    obtain ⟨C,k,hC⟩ := (hd.1 (K ×ˢ S) (Set.prod_mono hk Subset.rfl) (hc.prod hs)).transition r
    refine ⟨‖M‖+C,d+k,?_⟩
    filter_upwards [hC,hv] with A hC hv β m _ B U p T ord W hi
    let R := T.delay d
    have he := hC _ ((hi.delay d).wide S hs)
    change ∀ᶠ x in (R.wide S).flank i k,
      ‖(R.wide S).eval (Moving.pairOrd ord) (sideTail (top h) (.step V I H) r) x‖ ≤ Real.exp (C-r*(R.wide S).re i x) at he
    rw [Moving.sideTail_eq] at he
    have hy := hi.mono hk
    have ht := R.average_tail_join M (R.flank_atJoin i k) (hl.restrict (hy.wide S hs).subset)
      (hi.delay d).band (hv T hy) (R.wide_flank S he)
    rw [← Moving.sideTail_eq] at ht
    rw [← T.delay_flank]
    exact ht

theorem Development.average [CompleteSpace Y] [IsScalarTower ℝ ℂ Y] {D : Tree n (Y × X) (n+1)}
    (hd : L.Development (fun i => bg i ∘ Prod.fst) (J ×ˢ S) D) :
    L.Development bg J (Tree.average M D) := by
  have hs : IsCompact S := isCompact_iff_compactSpace.mpr inferInstance
  have : (𝓟 S).NeBot := principal_neBot_iff.mpr (nonempty_subtype.mp inferInstance)
  obtain ⟨d,ha⟩ := hd.tests
  refine ⟨hd.legal.average M,hd.side.active_average M hd.legal (d := d) ?_,d,?_⟩
  · filter_upwards [ha] with A ha β m _ B U p T ord K hi
    exact (ha _ (hi.wide S hs)).joint
  filter_upwards [ha] with A ha β m _ B U p T ord K hi
  let R := T.delay d
  have hw := hi.wide S hs
  have h : (R.wide S).Developed (Moving.pairOrd ord) D := ha _ hw
  refine ⟨R.near_average M (hd.legal.restrict hw.subset) (hi.delay d).band h.joint h.fits,
    R.active_joint_average M h.joint,?_⟩
  rw [Tree.average_root]
  filter_upwards [(R.every_wide S (O := R.zone (Fin.last n))).mp h.hol] with x hx
  exact analytic_meanRow M hx

end Hilbert16.Flags.Layout

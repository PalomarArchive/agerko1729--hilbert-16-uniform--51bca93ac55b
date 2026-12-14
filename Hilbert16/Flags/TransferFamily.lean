module

public import Hilbert16.Flags.AverageFits

@[expose] public section

/-! Transfer functions with jointly smooth rows and a holomorphic endpoint. -/

noncomputable section
open Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer CompactJet
variable {α : Type*} {β X Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  (L : Layout f l n) {A B U p : ℝ}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]

def JointAll (A : ℝ) (bg : Fin (n+1) → Y → ℂ) (J : Set Y) (D : Tree n Y q) (h : q ≤ n+1) : Prop :=
  ∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ} (T : L.Moving m A B U p)
    {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord → T.JointRows ord D h

def OuterAll (A : ℝ) (bg : Fin (n+1) → Y → ℂ) (J : Set Y) (V : Point n Y → ℂ) : Prop :=
  ∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ} (T : L.Moving m A B U p)
    {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord →
    ∀ᶠ x in T.points 0 (T.zone (Fin.last n)), AnalyticAt ℂ V (T.point ord x)

structure Family (bg : Fin (n+1) → Y → ℂ) (J : Set Y) (D : Tree n Y (n+1)) : Prop where
  tree : L.Certified bg J D le_rfl
  clean : D.Clean
  concentrates : ∀ᶠ A in atTop, L.ConcentratesAll A bg J D le_rfl
  joint : ∀ᶠ A in atTop, L.JointAll A bg J D le_rfl
  outer : ∀ᶠ A in atTop, L.OuterAll A bg J D.root

variable {L} {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {D : Tree n Y (n+1)} {V : Point n Y → ℂ}

omit [NormedSpace ℝ Y] in
lemma OuterAll.holo (h : L.OuterAll A bg J V) : L.HoloAll A bg J V := by
  intro β m _ B U p T ord K hi
  have hh := eventually_all.mpr fun j => (T.Z_hol (Fin.le_last j) 0).filter_mono (T.sectors 0 _)
  filter_upwards [h T hi,hh,(hi.band.higher (Fin.zero_le (Fin.last n))).hol] with x hx hz ho
  exact hx.comp_of_eq ((AnalyticAt.pi hz).prod ho) rfl

lemma Family.holo (h : L.Family bg J D) : ∀ᶠ A in atTop, L.HoloAll A bg J D.root :=
  h.outer.mono fun _ h => h.holo

lemma Family.restrict (h : L.Family bg J D) (hk : K ⊆ J) : L.Family bg K D := by
  refine ⟨h.tree.restrict hk,h.clean,h.concentrates.mono (fun _ h => h.restrict hk),?_,?_⟩
  · filter_upwards [h.joint] with A ha
    intro β m _ B U p T ord W hi
    exact ha T (hi.mono hk)
  filter_upwards [h.outer] with A ha
  intro β m _ B U p T ord W hi
  exact ha T (hi.mono hk)

lemma Family.analytic_center (h : L.Family bg J D) : AnalyticOnNhd ℂ D.centerValue J := by
  rw [Tree.center_array]
  exact h.tree.legal.analytic_array _

variable [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X] {S : Set X} [CompactSpace S]
  (M : C(S,ℂ) →L[ℂ] ℂ) {E : Tree n (Y × X) (n+1)}

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
lemma analytic_meanRow {V : Point n (Y × X) → ℂ} {y : Point n Y}
    (h : ∀ t ∈ S, AnalyticAt ℂ V (y.1,y.2,t)) : AnalyticAt ℂ (Tree.meanRow M V) y := by
  let g : Point n Y × X → ℂ := fun u => V (u.1.1,u.1.2,u.2)
  have hg (t) (ht : t ∈ S) : AnalyticAt ℂ g (y,t) :=
    (h t ht).comp_of_eq ((analyticAt_fst.comp analyticAt_fst).prod
      ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)) rfl
  exact analytic_mean M hg

theorem Family.average [Nonempty S] [CompleteSpace Y] [IsScalarTower ℝ ℂ Y]
    (h : L.Family (fun i => bg i ∘ Prod.fst) (J ×ˢ S) E) :
    L.Family bg J (Tree.average M E) := by
  have hs : IsCompact S := isCompact_iff_compactSpace.mpr inferInstance
  have : (𝓟 S).NeBot := principal_neBot_iff.mpr (nonempty_subtype.mp inferInstance)
  refine ⟨⟨h.tree.legal.average M,?_⟩,h.clean.average M,?_,?_,?_⟩
  · filter_upwards [h.joint,h.tree.fits] with A hj hf
    intro β m _ B U p T ord K hi
    have hw := hi.wide S hs
    exact T.fits_average M (h.tree.legal.restrict hw.subset) hi.band (hj _ hw) (hf _ hw)
  · filter_upwards [h.joint,h.concentrates] with A hj hc
    intro β m _ B U p T ord K hi
    have hw := hi.wide S hs
    exact T.concentrates_average M (h.tree.legal.restrict hw.subset) (hj _ hw) (hc _ hw)
  · filter_upwards [h.joint] with A hj
    intro β m _ B U p T ord K hi
    exact T.joint_average M (hj _ (hi.wide S hs))
  filter_upwards [h.outer] with A ho
  intro β m _ B U p T ord K hi
  rw [Tree.average_root]
  filter_upwards [(T.every_wide S (O := T.zone (Fin.last n))).mp (ho _ (hi.wide S hs))] with x hx
  exact analytic_meanRow M hx

end Hilbert16.Flags.Layout


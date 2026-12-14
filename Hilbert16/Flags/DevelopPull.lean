module

public import Hilbert16.Flags.DevelopOperation

@[expose] public section

/-! Reparametrization of the ordinary arguments, before or
after truncation of the negative branch. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type*} {β X Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p} {ord : β × ℂ → X}
  {g : X → Y} {D : Tree n Y q} {h : q ≤ n+1}

lemma Moving.NearFits.mapOrd (hf : T.NearFits (g ∘ ord) D h) : T.NearFits ord (Tree.mapOrd g D) h := by
  induction D with
  | pair => trivial
  | step V I H ih =>
    refine ⟨hf.1,fun t => ih t (hf.2.1 t),fun d => ?_⟩
    rw [← T.sideTail_eq,sideTail_mapOrd]
    change Expansion.Estimate _ _ (T.eval (g ∘ ord) (sideTail (top h) (.step V I H) d)) _
    rw [T.sideTail_eq]
    exact hf.2.2 d

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedSpace ℝ X] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ X] [IsScalarTower ℝ ℂ Y] [CompleteSpace Y]
  {bg : Fin (n+1) → Y → ℂ} {J W : Set X} {K : Set Y}

lemma Moving.ActiveJointRows.mapOrd [m.NeBot] (hc : T.ActiveJointRows (g ∘ ord) D h)
    (ho : T.OnBand ord W 0) (hg : AnalyticOnNhd ℂ g W) :
    T.ActiveJointRows ord (Tree.mapOrd g D) h := by
  induction D with
  | pair => trivial
  | step V I H ih =>
    refine ⟨?_,fun t => ih t (hc.2 t)⟩
    filter_upwards [hc.1] with δ hc
    filter_upwards [(ho.higher (Fin.zero_le (top h))).mem.filter_mono (T.active_zone _ δ 0),hc] with x hx hc
    have ha : AnalyticAt ℂ (fun w : ℂ × X => (w.1,g w.2)) (x.2,ord x) :=
      analyticAt_fst.prod ((hg _ hx).comp_of_eq analyticAt_snd rfl)
    exact ContDiffAt.comp (f := fun w : ℂ × X => (w.1,g w.2)) (x.2,ord x) hc ha.restrictScalars.contDiffAt

theorem Development.mapOrd {D : Tree n Y (n+1)} (hd : L.Development bg K D)
    (hg : AnalyticOnNhd ℂ g J) (hm : MapsTo g J K) :
    L.Development (fun i => bg i ∘ g) J (Tree.mapOrd g D) := by
  obtain ⟨d,ha⟩ := hd.tests
  refine ⟨hd.legal.mapOrd hg hm,hd.side.mapOrd hg hm,d,?_⟩
  filter_upwards [ha] with A ha β m _ B U p T ord W hi
  have hu := ha T (hi.compose hg hm)
  have hb := (hi.delay d).band
  refine ⟨hu.fits.mapOrd,hu.joint.mapOrd hb (hg.mono hi.subset),?_⟩
  rw [Tree.mapOrd_root]
  filter_upwards [(hb.higher (Fin.zero_le (Fin.last n))).mem,hu.hol] with x hx hc
  exact hc.comp_of_eq (analyticAt_fst.prod ((hg _ (hi.subset hx)).comp_of_eq analyticAt_snd rfl)) rfl

end Hilbert16.Flags.Layout



namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type*} {X Y : Type} {l : Filter α} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg bh : Fin (n+1) → Y → ℂ} {J K : Set Y} {y : Y}

lemma Moving.Inputs.change {β : Type} {m : Filter β} {A B U p : ℝ} {T : L.Moving m A B U p} {ord : β × ℂ → Y}
    (hi : T.Inputs bh J K ord) (he : ∀ y ∈ J, ∀ i, L.dep i → bg i y = bh i y) :
    T.Inputs bg J K ord := by
  refine ⟨hi.subset,hi.band,?_,hi.control⟩
  filter_upwards [hi.background,hi.band.mem] with w hw hm i ht
  exact (he _ (hi.subset hm) i ht).trans (hw i ht)

lemma side_change (he : ∀ y ∈ J, ∀ i, L.dep i → bg i y = bh i y) (i) :
    L.sideFilter bh J i ≤ L.sideFilter bg J i := by
  rintro s ⟨k,hk⟩
  refine ⟨k,?_⟩
  filter_upwards [hk] with A ha β m _ B U p T ord K hi
  exact ha T (hi.change he)

lemma SideTree.change {D : Tree n Y q} {h : q ≤ n+1} (hd : L.SideTree bg J D h)
    (he : ∀ y ∈ J, ∀ i, L.dep i → bg i y = bh i y) : L.SideTree bh J D h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨fun K hk hc => SideFit.make fun d => ?_,fun t => ih (hd.2 t)⟩
    obtain ⟨C,hC⟩ := (hd.1 K hk hc).transition d
    exact ⟨C,hC.filter_mono (side_change (fun _ hu => he _ (hk hu)) _)⟩

variable [NormedSpace ℝ Y] {D : Tree n Y (n+1)}

lemma Development.change (hd : L.Development bg J D) (he : ∀ y ∈ J, ∀ i, L.dep i → bg i y = bh i y) :
    L.Development bh J D := by
  obtain ⟨k,hk⟩ := hd.tests
  refine ⟨hd.legal,hd.side.change he,k,?_⟩
  filter_upwards [hk] with A ha β m _ B U p T ord K hi
  exact ha T (hi.change he)

end Hilbert16.Flags.Layout

namespace Hilbert16.Transfer.Tree
variable {X Y : Type} {n q : ℕ} {J : Set Y} {D : Tree n Y q}

lemma Cleared.trim_clean (h : D.Cleared J 0) {g : X → Y} (hg : ∀ x,g x ∈ J) :
    (D.trim.mapOrd g).Clean := by
  induction q with
  | zero =>
    cases D
    exact funext fun x => h.agrees (hg x)
  | succ q ih =>
    constructor
    · exact fun _ ht => ht.2
    change (D.trim.next 0 |>.mapOrd g).Clean
    rw [trim_center]
    exact ih h.next

end Hilbert16.Transfer.Tree

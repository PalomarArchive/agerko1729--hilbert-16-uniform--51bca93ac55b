module

public import Hilbert16.Transfer.Freeze.Zone
public import Hilbert16.Transfer.Release.Row

@[expose] public section

/-! The small-slope expansion, with admissible analytic
parameters and lattice charges, at all tested levels of
a ratio-saturated flag. -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace SmallSlope
variable {r i : Fin (n+1)} {V : L.View bg J r} {I : Type*} {M : Cluster.Letters I}
  {F : Cluster.Family M J} (P : SmallSlope V F)
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}
open Cluster (PhaseLimit)
open Cluster.Residue (Grid)
variable {t : Fin (n+1)}

open Moving
variable {q : Fin (n+1)} {a b : ℕ}

open Relative
variable {S : ℂ × Y → ℂ} {G : ℕ → Y → ℂ}

open Gevrey
variable {δ B' d : ℝ}


variable {e C : ℝ} {o : Prop} {g : Y → ℂ}


variable [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]

lemma valid (hi : r ≤ i) : P.Valid i P.value := by
  intro β m _ A B U p T ord K h hs
  refine ⟨(P.regular h hs.1.1 hi).row,(P.joint h hs.1.1 hi).row,(PoleSmall.const (∑' w,F.B.weightOf w)).mono ?_⟩
  refine Eventually.filter_mono ((T.annulus_zone _ _).trans (T.zone_le hi 0)) ?_
  filter_upwards [(h.band.higher (Fin.zero_le r)).mem,P.region h hs.1.1] with x hy hv
  rw [abs_norm]
  exact ((P.admits.endpoint hv (h.subset hy)).2).trans (le_abs_self _)

omit [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] in
lemma converges (hi : r ≤ i) : P.Converges i P.value F.zeroth := by
  intro β m _ A B U p T ord K h hs k hk y hy ho
  exact P.limit h hs.1.1 ((hk.trans (T.annulus_zone _ _)).trans (T.zone_le hi 0)) hy ho

variable [l.NeBot] {P} (ht : P.Saturated t) (hB : P.Window t B') (he : F.Reach e)
include ht hB he

theorem Saturated.supports_value (hi : r ≤ i) : P.Supports P.value i.isLt True F.zeroth := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases hi.eq_or_lt with rfl|hi
    · exact supports_index (fun _ hfr => freezing_value hfr le_rfl) 0 P.fast_origin P.fast_pos (P.valid le_rfl) (fun _ => P.converges le_rfl)
        ht.releases_fast (fun j => (ht.supports_row hB he j).imp And.left)
    have hn := ((Fin.zero_le _).trans_lt hi).ne'
    exact supports_lift (fun _ hfr => freezing_value hfr hi.le) (P.valid hi.le) (fun _ => P.converges hi.le) (Supports.lower hn (ih _ (prev_lt hn) (le_prev hi)))

omit ht hB he [IsScalarTower ℝ ℂ Y] [l.NeBot] in
/-- The root is the true analytic endpoint on the whole
ambient space, including off the dependent-coordinate identities.
Only child values have been replaced by representatives. -/
theorem Supports.frozen_family {Z : Point n Y → ℂ} (hZ : P.Supports Z le_rfl True g)
    (hw : P.FreeRow (Fin.last n) Z) (hv : P.Valid (Fin.last n) Z) (hl : P.Converges (Fin.last n) Z g)
    (ha : ∀ᶠ A in atTop, L.OuterAll A bg J Z) :
    ∃ D : Tree n Y (n+1), D.root=Z ∧ D.centerValue=g ∧ L.Family bg J D ∧ L.SideTree bg J D le_rfl ∧
      ∀ M,(∀ A ≥ M,P.SafeBook A) → L.FreezingOnTree M bg J D le_rfl := by
  obtain ⟨D,hD,hc⟩ := hZ
  specialize hc trivial
  cases D with
  | step W S H =>
    let D := Tree.step Z S H
    refine ⟨D,rfl,hc.eq,⟨⟨hD.legal,?_⟩,hc.clean,?_,?_,ha⟩,⟨?_,hD.side.2⟩,fun M hs => ⟨hw M hs,(hD.freezing M hs).2⟩⟩
    · filter_upwards [P.safeBook] with A hs
      intro β m _ B U p T ord K h
      have hh := hD.fits _ hs T h
      refine ⟨(hv T h hs).1,hh.2.1,fun d ε hε => (hh.2.2 d ε hε).mono ?_⟩
      filter_upwards [(hD.eval_eq h).filter_mono ((T.collar_zone _ 0 hε).trans (T.zone_le (Fin.zero_le _) 0))] with x hx
      change T.eval ord W x = T.eval ord Z x at hx
      simp only [Pi.sub_apply,hx,le_refl]
    · filter_upwards [P.safeBook] with A hs
      intro β m _ B U p T ord K h
      refine ⟨?_,(hc.limit _ hs T h).2⟩
      intro k hk y hy ho
      rw [show D.centerValue=g from hc.eq]
      exact hl T h hs hk hy ho
    · filter_upwards [P.safeBook] with A hs
      intro β m _ B U p T ord K h
      exact ⟨(hv T h hs).2.1,(hD.joint _ hs T h).2⟩
    intro K hk hk'
    refine SideFit.make fun d => ((hD.side.1 K hk hk').transition d).mono ?_
    filter_upwards [L.side_proper bg K (Fin.last n)] with x hx
    have hw : W x=Z x := hD.value hx
    change ‖Z x- _‖ ≤ ‖W x- _‖
    rw [hw]
    exact le_rfl

theorem Saturated.frozen_family : ∃ D : Tree n Y (n+1),
    D.root=P.value ∧ D.centerValue=F.zeroth ∧ L.Family bg J D ∧ L.SideTree bg J D le_rfl ∧
      ∀ M,(∀ A ≥ M,P.SafeBook A) → L.FreezingOnTree M bg J D le_rfl := by
  have hi := Fin.le_last r
  refine (ht.supports_value hB he hi).frozen_family (fun _ hs => freezing_value hs hi) (P.valid hi) (P.converges hi) ?_
  filter_upwards [P.safeBook] with A hs
  intro β m _ B U p T ord K h
  exact (P.analytic h hs.1.1).filter_mono (T.zone_le hi 0)

theorem Saturated.side_family : ∃ D : Tree n Y (n+1),
    D.root=P.value ∧ D.centerValue=F.zeroth ∧ L.Family bg J D ∧ L.SideTree bg J D le_rfl := by
  obtain ⟨D,hr,hc,hf,hd,_⟩ := ht.frozen_family hB he
  exact ⟨D,hr,hc,hf,hd⟩

theorem Saturated.family : ∃ D : Tree n Y (n+1),
    D.root = P.value ∧ D.centerValue = F.zeroth ∧ L.Family bg J D := by
  obtain ⟨D,hr,hc,hf,_⟩ := ht.side_family hB he
  exact ⟨D,hr,hc,hf⟩

end SmallSlope
end Hilbert16.Flags.Layout

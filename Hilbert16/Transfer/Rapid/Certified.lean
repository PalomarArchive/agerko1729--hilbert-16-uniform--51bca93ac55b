module

public import Hilbert16.Transfer.Freeze.Reciprocal
public import Hilbert16.Transfer.Rapid.Fast
public import Hilbert16.Transfer.Rapid.Normal

@[expose] public section

/-! Joint expansion with side bounds for the analytic
endpoint when damping dominates the elapsed time. -/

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

open Cluster.Rapid
variable {I' : Type*} {M' : Cluster.Letters I'} {F' : Cluster.Family M' J}
  {C D : ℝ}
open Gevrey Relative
variable {δ : ℝ} {o : Prop} {g : Y → ℂ}


variable [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] [l.NeBot]
    {P} (S : Scheme F' P.R.ω) (ht : P.Saturated t) (hB : P.Window t C)
include S ht hB

lemma Saturated.rapid_row (a : ℕ) : P.Supports (P.rapidRow S t a) r.isLt.le (a=0) S.origin := by
  have hh := ht.rapid_normal S hB (le_prev (max_lt ht.lt P.lt)) (prev_lt V.nonzero) a
  refine Supports.lower V.nonzero ?_
  by_cases hz : a=0
  · subst a
    rw [show P.rapidRow S t 0=P.rapidAt S t (P.finalUnit t) 0 by ext; simp [rapidRow,expMode]]
    exact hh
  have hk := P.produces_read (P.lower_read P.D a V.nonzero)
  rw [Complex.ofReal_natCast] at hk
  exact (hk.mul hh.produces).supports hz

theorem Saturated.rapid_support (hi : r ≤ i) : P.Supports (P.rapidValue S) i.isLt True S.origin := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases hi.eq_or_lt with rfl|hi
    · exact supports_index (fun _ hfr => freezing_rapidValue S hfr le_rfl) 0 (by simp) P.rapid_pos (P.rapid_valid S le_rfl) (fun _ => P.rapid_converges S le_rfl)
        (ht.rapid_fast S) (fun j => (ht.rapid_row S hB j).imp And.left)
    have hn := ((Fin.zero_le _).trans_lt hi).ne'
    exact supports_lift (fun _ hfr => freezing_rapidValue S hfr hi.le) (P.rapid_valid S hi.le) (fun _ => P.rapid_converges S hi.le) (Supports.lower hn (ih _ (prev_lt hn) (le_prev hi)))

theorem Saturated.rapid_frozen_family : ∃ D : Tree n Y (n+1),
    D.root=P.rapidValue S ∧ D.centerValue=S.origin ∧ L.Family bg J D ∧ L.SideTree bg J D le_rfl ∧
      ∀ M,(∀ A ≥ M,P.SafeBook A) → L.FreezingOnTree M bg J D le_rfl := by
  have hi := Fin.le_last r
  refine (ht.rapid_support S hB hi).frozen_family (fun _ hs => freezing_rapidValue S hs hi) (P.rapid_valid S hi) (P.rapid_converges S hi) ?_
  filter_upwards [P.safeBook] with A hs
  intro β m _ B U p T ord K h
  exact (P.rapid_analytic S h hs.1.1).filter_mono (T.zone_le hi 0)

theorem Saturated.rapid_family : ∃ D : Tree n Y (n+1),
    D.root=P.rapidValue S ∧ D.centerValue=S.origin ∧ L.Family bg J D ∧ L.SideTree bg J D le_rfl := by
  obtain ⟨D,hr,hc,hf,hd,_⟩ := ht.rapid_frozen_family S hB
  exact ⟨D,hr,hc,hf,hd⟩

end SmallSlope
end Hilbert16.Flags.Layout

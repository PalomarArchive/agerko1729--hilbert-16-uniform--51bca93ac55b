module

public import Hilbert16.Transfer.Release.Prefactors

@[expose] public section

/-! All compensation factors cancel on the fast collar,
where the true slope is transverse to the real axis. -/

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


def readyCell (t : Fin (n+1)) (a b : ℕ) := P.normalScale t a b * P.normal t (P.finalUnit t) a b
def readyRow (t : Fin (n+1)) (a : ℕ) := ∑ b ∈ P.admits.degrees a, P.readyCell t a b

lemma ready_eq (x : Point n Y) (ha : P.slopeAt t (P.finalUnit t) x=P.slope x) (hb : P.slope x ≠ 0) (a : ℕ) :
    P.readyRow t a x = P.row a x := by
  simp only [readyRow,row,Finset.sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [readyCell,normalScale,normal,cell,Pi.mul_apply,Pi.pow_apply,packetAt,phase,ha,inv_pow]
  rw [mul_assoc,inv_mul_cancel_left₀ (pow_ne_zero _ hb)]

lemma ready_origin : P.readyRow t 0 = P.normal t (P.finalUnit t) 0 0 := by
  funext x
  simp [readyRow,Cluster.Family.Small.degrees,readyCell,normalScale]

abbrev fasts := Index.actions P.R.pos P.rate
lemma fast_origin : P.fasts.rate 0 = 0 := by change P.frequency 0 = 0; simp [frequency]
lemma fast_pos (j : ℕ) : 0 ≤ P.fasts.rate j := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) P.R.pos.le) P.rate.le

variable [l.NeBot] {P} (ht : P.Saturated t)
include ht

theorem Saturated.releases_fast : P.Releases P.fasts (P.readyRow t) r P.value := by
  intro d
  have hh := (tendsto_natCast_atTop_atTop.atTop_mul_const P.R.pos).atTop_mul_const P.rate
  obtain ⟨N,h₀,hv⟩ := ((eventually_gt_atTop 0).and (hh.eventually_gt_atTop (16*|d|))).exists
  have hN : d < P.frequency N := by unfold frequency; linarith [le_abs_self d,abs_nonneg d]
  refine ⟨Finset.range (N+1),?_,?_⟩
  · intro j hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((frequency_strict P.R.pos P.rate).le_iff_le.mp
      (((P.fasts.mem_cut _ _).mp hj).trans hN.le)))
  intro β m _ A B U p T ord K h hs edge he
  refine (P.extract h hs.1.1 he d h₀ hv).mono ?_
  have hu := he.zone.trans (T.zone_le (Fin.zero_le r) 0)
  filter_upwards [(ht.slopeAt_eq h ht.full_unit).filter_mono hu,P.transverse h hs.1.1 he] with x hx hv
  have hp : T.eval ord P.slope x ≠ 0 := by intro he; simp [he] at hv; linarith
  simp only [Pi.sub_apply,Finset.sum_apply,Pi.mul_apply,eval,P.ready_eq _ hx hp]
  exact le_rfl

variable [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] (hB : P.Window t B') (he : F.Reach e)
include hB he

theorem Saturated.supports_row (a : ℕ) : P.Supports (P.readyRow t a) r.isLt.le (a=0) F.zeroth := by
  have hv := le_prev (max_lt ht.lt P.lt)
  have hn := prev_lt V.nonzero
  refine Supports.lower V.nonzero ?_
  by_cases ha : a=0
  · subst a; rw [P.ready_origin]
    exact (ht.supports_normal hB he hv hn 0 0).imp fun _ => ⟨rfl,rfl⟩
  have hh (b : ℕ) : P.Produces (P.readyCell t a b) (prev r).isLt :=
    (P.produces_read (P.normalScale_read ht a b)).mul (ht.supports_normal hB he hv hn a b).produces
  choose D hD using hh
  exact Produces.supports ⟨_,Works.sum _ (fun b _ => hD b)⟩ ha

end SmallSlope
end Hilbert16.Flags.Layout

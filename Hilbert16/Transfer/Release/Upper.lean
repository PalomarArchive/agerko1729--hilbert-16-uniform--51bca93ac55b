module

public import Hilbert16.Transfer.Freeze.Normal
public import Hilbert16.Transfer.Release.Normal

@[expose] public section

/-! When the slow clock is above the turning coordinate, its
coefficients are normalized meromorphic pieces. -/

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


abbrev slows := Index.actions P.R.pos P.slow
lemma slow_origin : P.slows.rate 0 = 0 := by change P.slowFreq 0 = 0; simp [slowFreq]
lemma slow_pos (j : ℕ) : 0 ≤ P.slows.rate j := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) P.R.pos.le) P.slow.le
lemma slow_range {N : ℕ} (hn : d < P.slowFreq N) : P.slows.cut d ⊆ Finset.range N := by
  intro j hj
  exact Finset.mem_range.mpr ((frequency_strict P.R.pos P.slow).lt_iff_lt.mp ((P.slows.mem_cut _ _).mp hj |>.trans_lt hn))

def normalTerm (t q : Fin (n+1)) (a b j : ℕ) := P.slowWeight j * P.pull t q (P.admits.regularPiece a b j)

lemma normalTerm_eq (t q : Fin (n+1)) (a b j : ℕ) :
    P.normalTerm t q a b j = (P.slopeAt t q)^P.admits.count a * P.slowTerm t q a b j := by
  funext x
  simp only [normalTerm,pull,Cluster.Family.Small.regularPiece,slowTerm,pieceAt,Pi.mul_apply,Pi.pow_apply]
  ring

variable {P} (ht : P.Saturated t)
include ht

lemma Saturated.releases_normal (hk : t ≤ P.s) (hq : q ≤ P.s) (a b : ℕ) :
    P.Releases P.slows (P.normalTerm t q a b) P.s (P.normal t q a b) := by
  intro d
  have hg := (tendsto_natCast_atTop_atTop.atTop_mul_const P.R.pos).atTop_mul_const P.slow
  obtain ⟨N,hN⟩ := (hg.eventually_gt_atTop (4*(|d|+1))).exists
  change 4*(|d|+1) < P.slowFreq N at hN
  refine ⟨Finset.range N,P.slow_range (by linarith [le_abs_self d,abs_nonneg d]),?_⟩
  intro β m _ A B U p T ord K h hs edge he
  refine (ht.slow_extract h hs.1 hk hq a b he d hN).mono ?_
  filter_upwards [(ht.slope_tiny h hs.1 hk P.lt hq).filter_mono he.annulus] with x hx
  have hh (j) : (Expansion.weight (T.Z P.s) (-P.slows.rate j)*T.eval ord (P.normalTerm t q a b j)) x =
      (T.eval ord (P.slopeAt t q) x)^P.admits.count a *
        (Expansion.weight (T.Z P.s) (-P.slowFreq j)*T.eval ord (P.slowTerm t q a b j)) x := by
    rw [P.normalTerm_eq]; exact mul_left_comm _ _ _
  simp only [Pi.sub_apply,Finset.sum_apply,hh,← Finset.mul_sum]
  change ‖(T.eval ord (P.slopeAt t q) x)^P.admits.count a * _ - _‖ ≤ _
  rw [← mul_sub,norm_mul,norm_pow]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx.2)

variable [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]

lemma Saturated.supports_upper (hB : P.Window t B') (he : F.Reach e)
    (hk : t < P.s) (hq : q < P.s) (a b : ℕ) :
    P.Supports (P.normal t q a b) P.s.isLt (a=0∧b=0) F.zeroth := by
  refine supports_index (fun _ hfr => ht.freezing_normal hk.le P.lt le_rfl hq.le hfr a b) 0 P.slow_origin P.slow_pos (ht.valid_normal le_rfl hk.le P.lt hq.le a b)
    (ht.converges_normal le_rfl hk.le P.lt hq.le) (ht.releases_normal hk.le hq.le a b) ?_
  intro j
  have hh := ht.supports_piece hB he (le_prev hk) ((prev_lt P.slow_ne).trans P.lt) (le_prev hq) a b j
  exact P.weighted j (hh.imp fun h => ⟨h.2.1,h.2.2,h.1⟩)

end SmallSlope
end Hilbert16.Flags.Layout

module

public import Hilbert16.Transfer.Freeze.Rapid
public import Hilbert16.Transfer.Rapid.Middle
public import Hilbert16.Transfer.Rapid.Degrees

@[expose] public section

/-! Slow release from the analytic packets when the slow
level is higher than the turning level. -/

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


variable {P} (S : Scheme F' P.R.ω) (ht : P.Saturated t)
include S ht

lemma Saturated.rapid_release (hk : t ≤ P.s) (hq : q ≤ P.s) (a : ℕ) :
    P.Releases P.slows (P.degreeTerm (fun j b => P.pull t q (S.piece a j b))) P.s (P.rapidAt S t q a) := by
  refine release_degrees ?_
  intro β m _ A B U p T ord K h hs edge he N hN
  let C := 2*∑' w,F'.B.weightOf w
  refine ⟨C,?_⟩
  filter_upwards [(ht.rapid_reserve S h hs.1 hk P.lt le_rfl hq a).filter_mono he.annulus,
    (h.band.higher (Fin.zero_le _)).mem.filter_mono he.zone,
    ((slow_large h hs.1 le_rfl).eventually_ge_atTop 0).filter_mono he.annulus] with x hx hy hr
  have hu := hx.tail (h.subset hy) le_rfl N
  simp only [Scheme.phase,inv_inv] at hu
  refine hu.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (mul_nonneg zero_le_two (tsum_nonneg F'.B.wpos)))
  have h₀ : (1:ℝ) ≤ N := by exact_mod_cast hN
  linarith [mul_nonneg P.R.pos.le hr,
    le_mul_of_one_le_left (mul_nonneg P.R.pos.le hr) h₀]

variable [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] [l.NeBot]

lemma Saturated.rapid_upper (hB : P.Window t C) (hk : t < P.s) (hq : q < P.s) (a : ℕ) :
    P.Supports (P.rapidAt S t q a) P.s.isLt (a=0) S.origin := by
  refine supports_index (fun _ hfr => ht.freezing_rapidAt S le_rfl hk.le P.lt hq.le hfr a) 0 P.slow_origin P.slow_pos (ht.rapid_validAt S hk.le P.lt le_rfl hq.le a)
    (ht.rapid_limitAt S hk.le P.lt le_rfl hq.le) (ht.rapid_release S hk.le hq.le a) ?_
  intro j
  refine supports_degree fun k => ?_
  have hh := ht.rapid_profile S (le_prev hk) ((prev_lt P.slow_ne).trans P.lt) (le_prev hq) hB a j k
  exact hh.imp fun h => ⟨h.2.1,h.1,h.2.2⟩

end SmallSlope
end Hilbert16.Flags.Layout

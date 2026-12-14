module

public import Hilbert16.Transfer.Rapid.Soft
public import Hilbert16.Transfer.Rapid.Degrees
public import Hilbert16.Transfer.Rapid.Middle

@[expose] public section

/-! Uniform slow-degree extraction from a smooth packet
and comparison on the turning collar or side. -/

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
  (hB : P.Window t C) (hδ : Room S.speed C δ t.val) (hh : P.s ≤ t)
include S ht hB hδ hh

theorem Saturated.rapid_flat (hq : q ≤ t) (a : ℕ) : P.Flat t (P.rapidAt S t q a) (P.rapidSoft S t q δ a) := by
  intro β m _ A B U p T ord K h hs edge he d
  let X := S.column a
  have hv := he.annulus
  have ho := ht.order_le (T := T) (L.child_lt ht.dep).le le_rfl hδ.pos (mul_nonneg X.base hB.1.le) hδ.one
  refine collar_estimate he (by linarith [hδ.pos] : 0 < δ/8) (C := 5*X.C) ?_ d
  filter_upwards [ho.filter_mono hv,(ht.window hB h hs.1 ht.lt hq).filter_mono hv,ht.contact h hs.1 hq he,
    (ht.pieceMargin h hs.1 le_rfl ht.lt hq).filter_mono hv,
    (base_mem S h hs.1 hh a).filter_mono hv] with x ho hx hc hm hy
  rw [Pi.sub_apply,P.rapidSoft_eq]
  refine X.compare hx hy ho fun k => ?_
  have hv : ‖T.eval ord (P.slopeAt t q) x - T.eval ord (P.slopeAt t q) x‖ ≤
      2*Grid.width (T.breadth t x) (T.eval ord (P.slopeAt t q) x) := by rw [sub_self,norm_zero]; linarith [hm.positive]
  exact S.packet_error hy (vertical_inverse (hm.disc hv).1 (norm_pos_iff.mp hm.ne) (hc.disc hm hv)) k

lemma Saturated.rapid_drop (hk : L.child t ≤ P.s) (hq : q ≤ P.s) (a : ℕ) :
    P.Releases P.slows (P.degreeTerm (fun j b => P.smoothAt t q δ (S.jet a j b))) P.s (P.rapidSoft S t q δ a) := by
  refine release_degrees ?_
  intro β m _ A B U p T ord K h hs edge he N _
  refine ⟨4*S.budget a 0,?_⟩
  have hv := he.annulus
  have ho := ht.order_le (T := T) hk hh hδ.pos (mul_nonneg hδ.base hB.1.le) hδ.one
  let D := 3*Cluster.Rapid.rate P.R.ω 1 a
  have hp : 0 < D := mul_pos (by norm_num) (S.rate_pos a)
  have hh := Real.tendsto_exp_atTop.comp ((slow_large h hs.1 le_rfl).const_mul_atTop (by linarith [P.R.pos] : 0 < P.R.ω/4))
  filter_upwards [ho.filter_mono hv,(ht.window hB h hs.1 P.lt hq).filter_mono hv,
    (base_mem S h hs.1 le_rfl a).filter_mono hv,(amp_decay h hs.1 le_rfl).filter_mono hv,
    (hh.eventually_ge_atTop D).filter_mono hv] with x ho hx hy ha hb
  simp only [P.rapidSoft_eq,P.smooth_eq]
  refine (S.approx_tail hy hx ho N).trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) (S.budget_pos _ _)))
  have hu := mul_le_mul hb ha (norm_nonneg _) (Real.exp_pos _).le
  refine (pow_le_pow_left₀ (mul_nonneg hp.le (norm_nonneg _)) hu N).trans_eq ?_
  simp only [Function.comp_apply,← Real.exp_add,← Real.exp_nat_mul]
  congr 1; ring

end SmallSlope
end Hilbert16.Flags.Layout

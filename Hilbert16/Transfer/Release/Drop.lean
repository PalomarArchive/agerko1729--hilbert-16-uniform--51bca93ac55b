module

public import Hilbert16.Transfer.Release.Turn

@[expose] public section

/-! Release of the damped degrees before (or simultaneously
with) the turn, by a common geometric estimate. -/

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


def softTerm (t q : Fin (n+1)) (δ : ℝ) (a b j : ℕ) :=
  P.slowWeight j * P.smoothAt t q δ (P.admits.jet (P.admits.count a) a b j)

lemma weight_damp (j : ℕ) (x : Point n Y) :
    Complex.exp (-(P.slowFreq j:ℂ)*x.1 P.s)*P.slowWeight j x = P.damp x^j := by
  rw [slowWeight,damp,Cluster.Family.Small.damping,← Complex.exp_add,← Complex.exp_nat_mul]
  congr 1
  simp only [W,View.Clock.high,slowFreq,Complex.ofReal_mul,Complex.ofReal_natCast]
  ring

variable {P} (ht : P.Saturated t) (hB : P.Window t B') (he : F.Reach e)
  (hδ : Room (P.admits.speed e) B' δ t.val) (hh : P.s ≤ t) (hk : L.child t ≤ P.s) (hq : q ≤ P.s)
include ht hB he hδ hh hk hq

lemma Saturated.releases_soft (a b : ℕ) :
    P.Releases P.slows (P.softTerm t q δ a b) P.s (P.soft t q δ a b) := by
  intro d
  have hg := (tendsto_natCast_atTop_atTop.atTop_mul_const P.R.pos).atTop_mul_const P.slow
  obtain ⟨N,hN⟩ := (hg.eventually_gt_atTop (2*|d|)).exists
  change 2*|d| < P.slowFreq N at hN
  let C := 4*P.admits.total (P.admits.count a) e
  refine ⟨Finset.range N,P.slow_range (by linarith [le_abs_self d,abs_nonneg d]),?_⟩
  intro β m _ A B U p T ord K h hs edge hε
  refine ⟨C,?_⟩
  have hv := hε.annulus
  have ho := ht.order_le (T := T) hk hh hδ.pos (mul_nonneg hδ.base hB.1.le) hδ.one
  filter_upwards [ho.filter_mono hv,(ht.window hB h hs.1 P.lt hq).filter_mono hv,
    (damp_mem h hs.1 le_rfl).filter_mono hv,(slow_lower h hs.1 le_rfl).filter_mono hv,
    ((T.re_large P.s 0).eventually_ge_atTop 0).filter_mono hε.zone] with x ho hx hy hl hr
  have hu (j) : (Expansion.weight (T.Z P.s) (-P.slows.rate j)*T.eval ord (P.softTerm t q δ a b j)) x =
      approx (δ*T.modulus t x) (P.admits.jet (P.admits.count a) a b j)
        (T.eval ord (P.slopeAt t q) x,ord x)*(T.eval ord P.damp x)^j := by
    rw [Pi.mul_apply,Expansion.weight,Complex.ofReal_neg,← P.smooth_eq]
    let w := T.point ord x
    change Complex.exp (-(P.slowFreq j:ℂ)*w.1 P.s)*(P.slowWeight j w*_) = _
    rw [← mul_assoc,P.weight_damp,mul_comm]
    rfl
  simp only [Pi.sub_apply,Finset.sum_apply,P.soft_eq,hu]
  refine (P.admits.approx_tail he hy.2 (mem_ball_zero_iff.mp hy.1).le hx ho a b N).trans ?_
  change C*‖T.eval ord P.damp x‖^N ≤ Real.exp (C-d*T.re P.s x)
  rw [damp_norm,← Real.exp_nat_mul]
  refine (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp C] : C ≤ Real.exp C) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  unfold slowFreq at hN
  linarith only [mul_le_mul_of_nonneg_left hl (mul_nonneg (Nat.cast_nonneg N) P.R.pos.le),
    mul_le_mul_of_nonneg_right hN.le hr,mul_le_mul_of_nonneg_right (le_abs_self d) hr]

end SmallSlope
end Hilbert16.Flags.Layout

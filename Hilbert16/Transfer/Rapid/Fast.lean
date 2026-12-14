module

public import Hilbert16.Transfer.Rapid.Value
public import Hilbert16.Transfer.Rapid.Middle

@[expose] public section

/-! Leading expansion in the fast damping exponent. -/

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


abbrev rapidIndex := Index.actions zero_lt_one P.rate
@[simp] lemma rapid_freq (a : ℕ) : P.rapidIndex.rate a = a*P.ρ := by change a*1*P.ρ = _; rw [mul_one]
lemma rapid_pos (a : ℕ) : 0 ≤ P.rapidIndex.rate a := by rw [P.rapid_freq]; exact mul_nonneg (Nat.cast_nonneg _) P.rate.le

def rapidRow (S : Scheme F' P.R.ω) (t : Fin (n+1)) (a : ℕ) :=
  (fun x => expMode a (P.D.low r x))*P.rapidAt S t (P.finalUnit t) a

lemma rapidRow_eq (S : Scheme F' P.R.ω) {x : Point n Y}
    (hh : P.slopeAt t (P.finalUnit t) x=P.slope x)
    (hz : (P.slope x)⁻¹*P.W x=P.Q x) (a : ℕ) :
    Complex.exp (-(P.rapidIndex.rate a:ℂ)*x.1 r)*P.rapidRow S t a x =
      expMode a ((P.slope x)⁻¹*P.W x)*S.packet a (S.phase (P.slope x)⁻¹ (P.W x) x.2) := by
  simp only [rapidRow,Pi.mul_apply,rapidAt,hh,hz,Scheme.phase,inv_inv,baseAt,expMode,rapid_freq,
    Q,View.Clock.high,Complex.ofReal_mul,Complex.ofReal_natCast,← mul_assoc,← Complex.exp_add]
  congr 2; ring

variable [l.NeBot] {P} (S : Scheme F' P.R.ω) (ht : P.Saturated t)
include S ht

theorem Saturated.rapid_fast : P.Releases P.rapidIndex (P.rapidRow S t) r (P.rapidValue S) := by
  intro d
  have hh := tendsto_natCast_atTop_atTop.atTop_mul_const P.rate
  obtain ⟨N,h₀,hv⟩ := ((tendsto_natCast_atTop_atTop.eventually_gt_atTop P.R.ω).and (hh.eventually_gt_atTop (8*|d|))).exists
  have hN : d < P.rapidIndex.rate N := by rw [P.rapid_freq]; linarith [le_abs_self d,abs_nonneg d]
  refine ⟨Finset.range (N+1),?_,?_⟩
  · intro j hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((frequency_strict zero_lt_one P.rate).le_iff_le.mp
      (((P.rapidIndex.mem_cut _ _).mp hj).trans hN.le)))
  intro β m _ A B U p T ord K h hs edge he
  let C := (1+2*((N:ℝ)+1))*(∑' w,F'.B.weightOf w)
  refine ⟨C,?_⟩
  have hu := he.zone.trans (T.zone_le (Fin.zero_le r) 0)
  have ha := hs.1.1
  filter_upwards [(ht.slopeAt_eq h ht.full_unit).filter_mono hu,(P.rapid_mul h ha).filter_mono he.zone,
    (P.rapid_zone h ha F'.B.pos).filter_mono he.zone,ht.rapid_border S h hs.1 he N,h.band.mem.filter_mono hu,
    (P.lower h ha).filter_mono he.zone,(P.spread h ha).filter_mono he.zone,
    ((T.re_large _ _).eventually_ge_atTop 0).filter_mono he.zone] with x hc hm hz hr hy hl hb hv'
  obtain ⟨_,hz⟩ := hz
  let w := T.eval ord P.W x
  let c := (T.eval ord P.slope x)⁻¹
  have hw : 0 ≤ w.re := (hz.1.trans hz.2.2.1).le
  have hs : w.re ≤ (c*w).re := by
    rw [← hm] at hb
    change P.R.K*w.re < (c*w).re/4 at hb
    linarith [le_mul_of_one_le_left hw P.R.one]
  have he := hr.extraction (h.subset hy) hz (mul_le_mul h₀.le hs hw (Nat.cast_nonneg _))
  have hg (a : ℕ) : (Expansion.weight (T.Z r) (-P.rapidIndex.rate a)*T.eval ord (P.rapidRow S t a)) x =
      expMode a (c*w)*S.packet a (S.phase c w (ord x)) := by
    rw [Pi.mul_apply,Expansion.weight,Complex.ofReal_neg]
    exact P.rapidRow_eq S hc hm a
  have hh : T.eval ord (P.rapidValue S) x = F'.endpt ((c,w),ord x) := by
    unfold c w eval rapidValue slope; rw [inv_div]; rfl
  simp only [Pi.sub_apply,Finset.sum_apply,hg,hh]
  refine he.trans ((mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp C] : C ≤ Real.exp C) (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add,Real.exp_le_exp,hm]
  linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) N),
    mul_le_mul_of_nonneg_right hv.le hv',mul_le_mul_of_nonneg_right (le_abs_self d) hv']

end SmallSlope
end Hilbert16.Flags.Layout

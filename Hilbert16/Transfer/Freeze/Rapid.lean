module

public import Hilbert16.Transfer.Freeze.Slow
public import Hilbert16.Transfer.Rapid.Middle

@[expose] public section

/-! Uniform disk bounds and freezing for the reciprocal-slope
packets. -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Layout.SmallSlope
open Transfer Moving Cluster.Residue
variable {α β Y : Type} {l : Filter α} {m : Filter β} [m.NeBot] {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {T : L.Moving m A B U p}
  {ord : β × ℂ → Y} {i q t r : Fin (n+1)} {B' δ M η e : ℝ}
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {V : L.View bg J r} {I : Type*} {D : Cluster.Letters I} {F : Cluster.Family D J}
  {P : SmallSlope V F} {H : Point n Y → ℂ}

open Cluster.Rapid
variable {I' : Type*} {D' : Cluster.Letters I'} {F' : Cluster.Family D' J}
  (S : Scheme F' P.R.ω)

variable (h : T.Inputs bg J K ord) (hs : P.Safe A) (hv : P.s ≤ i) (e : ℝ)
include h hs hv

lemma halo_slow_poly (C : ℝ) (N : ℕ) :
    ∀ᶠ v in T.halo ord i e,C*T.val P.s v.1^N < (P.W v.2).re := by
  have hu := (T.halo_zone ord i e).mono_right (T.zone_le hv 0)
  filter_upwards [hu.eventually (P.slow_poly h hs (2*C) N),(halo_slow h hs hv e).2] with v ha hb
  linarith only [ha,hb.2]

lemma halo_slow_mod : ∀ᶠ v in T.halo ord i e, ‖P.W v.2‖ ≤ Real.exp (3*T.val P.s v.1) := by
  have hu := (T.halo_zone ord i e).mono_right (T.zone_le hv 0)
  filter_upwards [hu.eventually (P.slow_mod h hs),P.E.high_halo h hv P.σ e,
    hu.eventually ((T.val_large P.s 0 _).eventually_ge_atTop 1)] with v ha hb hc
  let x := T.val P.s v.1
  have hh := (norm_sub_norm_le (P.W v.2) (T.eval ord P.W v.1)).trans hb.2
  change 1 ≤ x at hc
  have hy : 1 ≤ Real.exp (2*x) := Real.one_le_exp (by linarith)
  have hz : 2 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  change _ ≤ Real.exp (2*x) at ha
  change _ ≤ Real.exp (3*x)
  rw [show 3*x=2*x+x by ring,Real.exp_add]
  linarith [mul_le_mul_of_nonneg_left hz (zero_le_one.trans hy)]

omit h hs hv
variable (ht : P.Saturated t) (hk : t ≤ i) (hi : i < r) (hv : P.s ≤ i) (hq : q ≤ i)
include S ht hk hi hv hq

lemma Saturated.disk_rapid (a : ℕ) : P.DiskBound i t q 2 P.baseAt (S.packet a) := by
  intro β m _ A B U p T ord K h hs e he
  have hc := ((rapid_price (T := T) (P := P) (t := t) hi a).mul (PoleSmall.const (∑' w,F'.B.weightOf w))).mul (PoleSmall.const 2)
  refine ⟨_,hc,?_⟩
  have hs' := halo_slow h hs.1.1 hv e
  filter_upwards [(T.halo_annulus ord i e he).eventually (ht.pieceMargin h hs.1 hk hi hq),hs'.2,
    ht.halo_afford h hv e hs.1 hi he (S.bill_pos a),
    hs'.1.eventually_gt_atTop 1,(hs'.1.const_mul_atTop P.R.pos).eventually_ge_atTop 32,
    halo_slow_mod h hs.1.1 hv e,halo_slow_poly h hs.1.1 hv e (48/P.R.ω) 1,
    h.band.halo_open i e F.openJ h.subset] with v hm hu hb hz hw hmod hn hy
  have ha := hu.1
  have he : P.W v.2 ≠ 0 := by intro he; rw [he,Complex.zero_re] at hz; linarith
  refine ⟨(((ha.pow 2).mul (analyticAt_const.mul ha).cexp).prod (ha.inv he)).prod analyticAt_snd,fun c hd => ?_⟩
  rw [pow_one,div_mul_eq_mul_div,div_lt_iff₀ P.R.pos] at hn
  have hr := S.paid hm hb hz hw (hmod.trans (Real.exp_le_exp.mpr (by linarith))) hd
  have hg := hr.mem hy
  simp only [Scheme.phase,inv_inv] at hg
  exact ⟨S.packet_hol hg,(S.powers hg le_rfl).price⟩

theorem Saturated.freezing_rapidAt [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] (hs : ∀ A ≥ M,P.SafeBook A)
    (a : ℕ) : L.FreezingOn M bg J i (P.rapidAt S t q a) := by
  refine ht.freezing_disk hk hi hq hs two_pos ?_ (ht.disk_rapid S hv hk hi hq a)
  intro z _
  exact Prod.ext (congrArg (amps P.R.ω) (P.E.high_lowerPoint hv P.σ z).symm) rfl

end Hilbert16.Flags.Layout.SmallSlope

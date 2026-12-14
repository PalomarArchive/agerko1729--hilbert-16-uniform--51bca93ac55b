module

public import Hilbert16.Flags.TrialRobust

@[expose] public section

/-! The margin at the side survives a polynomial loss in the speed.
The first sector stays strictly inside the strip of width two. -/

noncomputable section
open Function Filter Set Topology Asymptotics
namespace Hilbert16.Flags.Layout
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {R : L.Ray m} {B A p q : ℝ} {i : Fin (n+1)} {d : ℕ}

def strictZone (L : Layout f l n) (a : α) (b : Fin (n+1) → ℂ → ℂ)
    (A B p : ℝ) (i : Fin (n+1)) : Set ℂ :=
  {z ∈ L.targetZone a b A B p i | |(L.path a b i z).im| < Real.pi/2 ∧
    0 < (L.sideFn a b i A p z).re ∧ |z.im| * L.rate a b i z.re < 2}

def zoneReserve (p q : ℝ) (d : ℕ) := ((q-p)/(1+2*(q-p)))/(4*4^(d+1))

lemma zoneReserve_pos (hq : p < q) : 0 < zoneReserve p q d := by
  have := sub_pos.mpr hq
  unfold zoneReserve
  positivity

private lemma margin_loss {X D Z : ℝ} (hx : 1 ≤ X) (hl : X/2 ≤ D) (hz : 0 < Z)
    (hd : p ≤ (d:ℝ)) :
    Z / (4*4^(d+1)) ≤ (Z / (4*(2*X)^(p+1))) * D^(d+1) := by
  have ht : 0 < D := by linarith
  have hh : (2*X)^(p+1) ≤ (2*X)^(d+1) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
  have hv := hh.trans (pow_le_pow_left₀ (by linarith) (show 2*X ≤ 4*D by linarith) _)
  rw [mul_pow] at hv
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left hv hz.le]

theorem Ray.Smooth.zone_reserve [l.NeBot] (h : R.Smooth) {w : β → ℝ}
    (hw : Width m w (R.D i)) (hb : R.Controlled w i)
    (ha : 0 ≤ A) (hp : 2 ≤ p) (hq : p < q) (hd : p ≤ (d:ℝ)) :
    ∀ᶠ u in R.sector w i, 0 ≤ (sample (R.side i A p) u).re →
      |u.2| * R.D i u.1 < 2 ∧ 2 ≤ (sample (R.P i) u).re ∧
      zoneReserve p q d ≤ Real.cos (R.angle i u) * R.D i u.1^(d+1) ∧
      zoneReserve p q d * R.Z i u.1 ≤ (sample (R.side i A q) u).re * R.D i u.1^(d+1) := by
  have hv := (h.angular i hw hb).value
  have he : 0 < 2-Real.pi/2 := by linarith [Real.pi_lt_four]
  have hdiff := ((hv.angle_error hw).abs.eventually_lt_const (show |(0:ℝ)| < 2-Real.pi/2 by rwa [abs_zero]))
  filter_upwards [hdiff.filter_mono inf_le_left, R.in_sector,
    ((hv.real_error hw).eventually_const_le (by norm_num : (-1:ℝ)<0)).filter_mono inf_le_left,
    R.sector_fst.eventually ((R.grows i).1.eventually_ge_atTop 3),
    R.sector_fst.eventually (h.rates i).logRate.lower,
    h.realZ_bounds hw hb,h.later_sum_nonneg hw hb,h.side_margin hw hb p q,h.side_buffer hw hb A p]
    with u he ht hreal hx hl hz hh hm hb hside
  have hD : 0 ≤ R.D i u.1 := by linarith
  have hw' := abs_sub_abs_le_abs_sub (u.2*R.D i u.1) (R.angle i u)
  rw [abs_mul,abs_of_nonneg hD,abs_sub_comm] at hw'
  change |R.angle i u - u.2*R.D i u.1| < _ at he
  refine ⟨by linarith, by linarith, ?_⟩
  let t := (q-p)/(1+2*(q-p))
  have ht' : 0 < q-p := sub_pos.mpr hq
  have htp : 0 < t := by unfold t; positivity
  have hth : t ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hZ := R.Z_pos i u.1
  have hpow := pow_nonneg hD (d+1)
  have hsmall : R.Z i u.1 / (4*4^(d+1)) ≤ R.margin i p u.1 * R.D i u.1^(d+1) :=
    margin_loss (by linarith) hl hZ hd
  have hangle : R.margin i p u.1 ≤ 2 * R.Z i u.1 * Real.cos (R.angle i u) := by
    linarith [hb p ⟨hp,le_rfl⟩ hside,mul_nonneg ha hh,hz.2]
  have hbound : t * R.margin i p u.1 ≤ (sample (R.side i A q) u).re :=
    (le_add_of_nonneg_right hside).trans (hm p ⟨hp,le_rfl⟩ q ⟨hq.le,le_rfl⟩ A A le_rfl)
  constructor
  · apply le_of_mul_le_mul_right _ hZ
    calc
      _ = t * (R.Z i u.1 / (4*4^(d+1))) := by unfold zoneReserve t; ring
      _ ≤ (1/2)*(2*R.Z i u.1*Real.cos (R.angle i u) * R.D i u.1^(d+1)) :=
        mul_le_mul hth (hsmall.trans (mul_le_mul_of_nonneg_right hangle hpow)) (by positivity) (by norm_num)
      _ = _ := by ring
  calc
    _ = t * (R.Z i u.1 / (4*4^(d+1))) := by unfold zoneReserve t; ring
    _ ≤ t * (R.margin i p u.1 * R.D i u.1^(d+1)) := mul_le_mul_of_nonneg_left hsmall htp.le
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hbound hpow
end Hilbert16.Flags.Layout

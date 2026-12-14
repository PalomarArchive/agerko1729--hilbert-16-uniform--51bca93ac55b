module

public import Hilbert16.Transfer.Slopes.Direction
public import Hilbert16.Transfer.Residue.Limit

@[expose] public section

/-! Independent large and small affine clocks in a flag. -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical

structure SmallSlope {r : Fin (n+1)} (V : L.View bg J r) {I : Type*} {M : Cluster.Letters I}
    (F : Cluster.Family M J) where
  s : Fin (n+1)
  lt : s < r
  dep : L.dep s
  D : V.Clock
  E : V.Clock
  ρ : ℝ
  σ : ℝ
  rate : 0 < ρ
  slow : 0 < σ
  R : Cluster.Residue.Grid
  admits : F.Small R

namespace SmallSlope
variable {r i : Fin (n+1)} {V : L.View bg J r} {I : Type*} {M : Cluster.Letters I}
  {F : Cluster.Family M J} (P : SmallSlope V F)
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}

def Q := P.D.high r P.ρ
def W := P.E.high P.s P.σ
def slope (x : Point n Y) := P.W x/P.Q x
def coords (x : Point n Y) := ((P.slope x,P.Q x),x.2)
def value := F.endpt ∘ P.coords

def Safe (A : ℝ) := 0 < A ∧ P.D.mass/A < P.ρ/2 ∧ P.E.mass/A < P.σ/2 ∧ 16*P.σ*P.R.K < A*P.ρ

lemma safe : ∀ᶠ A in atTop, P.Safe A := by
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_gt_atTop (P.D.mass/(P.ρ/2)),
    eventually_gt_atTop (P.E.mass/(P.σ/2)),eventually_gt_atTop (16*P.σ*P.R.K/P.ρ)] with A hA hD hE h
  rw [div_lt_iff₀ (half_pos P.rate)] at hD
  rw [div_lt_iff₀ (half_pos P.slow)] at hE
  exact ⟨hA,(div_lt_iff₀ hA).mpr (by rwa [mul_comm]),(div_lt_iff₀ hA).mpr (by rwa [mul_comm]),
    (div_lt_iff₀ P.rate).mp h⟩

def unit (x : Point n Y) := (P.W x/x.1 P.s)/(P.Q x/x.1 r)
def ratio (x : Point n Y) := x.1 P.s/x.1 r

lemma factor (x : Point n Y) (hs : x.1 P.s ≠ 0) (hr : x.1 r ≠ 0) :
    P.slope x=P.unit x*P.ratio x := by
  unfold slope unit ratio
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  calc
    _ = P.W x*(P.Q x)⁻¹ * ((x.1 P.s)⁻¹*x.1 P.s)*(x.1 r*(x.1 r)⁻¹) := by simp [hs,hr]
    _ = _ := by ring

omit [m.NeBot] in
lemma factor_at (x : β × ℂ) : T.eval ord P.slope x=T.eval ord P.unit x*T.eval ord P.ratio x :=
  P.factor _ (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)

omit [m.NeBot] in
lemma ratio_zero : Tendsto (T.eval ord P.ratio) (T.points 0 (T.zone r)) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [(T.modulus_order P.lt (half_pos he) 0).filter_mono (T.sectors 0 r)] with x hx
  change dist (T.Z P.s x/T.Z r x) 0 < _
  rw [dist_zero_right,norm_div,← T.modulus_eq,← T.modulus_eq]
  exact ((div_le_iff₀ (show 0 < T.modulus r x from Real.exp_pos _)).mpr hx).trans_lt (half_lt_self he)

variable (h : T.Inputs bg J K ord)
include h

lemma normalized : Tendsto (T.eval ord P.unit) (T.points 0 (T.zone r)) (𝓝 ((P.σ/P.ρ:ℝ):ℂ)) := by
  have ht := (P.E.high_tends (ρ := P.σ) (s := P.s) h).mono_left (T.zone_le P.lt.le 0)
  rw [Complex.ofReal_div]
  exact ht.div (P.D.high_tends (ρ := P.ρ) (s := r) h) (by simp [P.rate.ne'])

lemma small : Tendsto (T.eval ord P.slope) (T.points 0 (T.zone r)) (𝓝 0) := by
  have ht := (P.normalized h).mul (P.ratio_zero (T := T) (ord := ord))
  rw [mul_zero] at ht
  exact ht.congr' (.of_forall fun _ => (P.factor_at _).symm)

lemma good : ∀ᶠ x in T.points 0 (T.zone r), P.R.Good (T.eval ord P.slope x) := by
  have ht := P.normalized h
  have hu := div_pos P.slow P.rate
  have he := (Complex.continuous_re.continuousAt.tendsto.comp ht).eventually_const_lt hu
  have hd := (Complex.continuous_im.continuousAt.abs.tendsto.comp ht).eventually_lt (ht.norm.div_const 8)
    (by simp only [Complex.ofReal_im,abs_zero,Complex.norm_real,Real.norm_of_nonneg hu.le]; exact div_pos hu (by norm_num))
  have ha := ((P.small h).norm.const_mul P.R.K).eventually_lt_const (by simp : P.R.K*‖(0:ℂ)‖ < 1/8)
  filter_upwards [ha,he,hd,(T.tilt_pos P.lt 0).filter_mono (T.sectors 0 r)] with x ha he hd hv
  refine ⟨ha,?_⟩
  let u := T.eval ord P.unit x
  let v := T.eval ord P.ratio x
  change 0 < u.re at he
  change |u.im| < ‖u‖/8 at hd
  change 0 ≤ v.re at hv
  have hv' : 0 < ‖v‖ := norm_pos_iff.mpr (div_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
  rw [P.factor_at]
  change -‖u*v‖/8 < (u*v).re
  rw [norm_mul,Complex.mul_re]
  have hi := (le_abs_self (u.im*v.im)).trans_eq (abs_mul _ _)
  linarith [mul_nonneg he.le hv,mul_lt_mul_of_pos_right hd hv',
    mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm v) (abs_nonneg u.im)]

end SmallSlope
end Hilbert16.Flags.Layout


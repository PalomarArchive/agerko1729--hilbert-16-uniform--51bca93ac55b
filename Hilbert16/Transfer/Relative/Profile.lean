module

public import Hilbert16.Transfer.Relative.Jet

@[expose] public section

/-! A pole of polynomial growth and its Gevrey jet on a
buffered vertical sector. The admissible disk contracts by a
fixed factor upon taking a Taylor coefficient. -/

noncomputable section

namespace Hilbert16.Transfer.Relative

open Set Filter Topology Gevrey Slow Cluster.Residue
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {J : Set Y} {R : Grid} {F : ℂ × Y → ℂ} {H : ℕ → Y → ℂ}
  {c d : ℂ} {v : ℝ} {y : Y} {x : ℂ × Y} {C K : ℝ}

lemma major_mono {D L : ℝ} (hc : 0 ≤ C) (hk : 0 ≤ K) (h : C ≤ D) (hh : K ≤ L) (j : ℕ) :
    major C K j ≤ major D L j := by unfold major; have := hc.trans h; gcongr

lemma major_absorb (a b : ℝ) (j : ℕ) : a*major C K j*b^j = major (a*C) (K*b) j := by
  rw [major,major,mul_pow]; ring

structure Column (J : Set Y) (H : ℕ → Y → ℂ) where
  C : ℝ
  K : ℝ
  base : 0 ≤ K
  pref : 0 ≤ C
  hol : ∀ j, AnalyticOnNhd ℂ (H j) J
  bound : ∀ j y, y ∈ J → ‖H j y‖ ≤ major C K j

variable (P : Column J H)

lemma Column.term (hy : y ∈ J) (j) : ‖jets H j (c,y)‖ ≤ major P.C (P.K*‖c‖) j := by
  rw [jets,norm_mul,norm_pow]
  refine (mul_le_mul_of_nonneg_right (P.bound j _ hy) (by positivity)).trans_eq ?_
  unfold major; rw [mul_pow]; ring

def Column.act (P : Column J H) (k : ℕ) : Column J (action H k) where
  C := P.C
  K := 2*P.K
  base := mul_nonneg zero_le_two P.base
  pref := P.pref
  hol j _ hy := analyticAt_const.mul (P.hol j _ hy)
  bound j y hy := by
    rw [action,norm_mul]
    refine (mul_le_mul (weight_le k j) (P.bound _ _ hy) (norm_nonneg _) (by positivity)).trans_eq ?_
    unfold major; rw [mul_pow]; ring

structure Profile (R : Grid) (J : Set Y) (F : ℂ × Y → ℂ) (H : ℕ → Y → ℂ) extends Column J H where
  η : ℝ
  pos : 0 < η
  short : η ≤ 1
  degree : ℕ
  disk : ∀ {c v}, R.Margin c v → ∀ {d}, ‖d-c‖ ≤ η*Grid.width v c → ∀ {y}, y ∈ J →
    AnalyticAt ℂ F (d,y) ∧ ‖F (d,y)‖ ≤ C/(Grid.width v c)^degree
  error : ∀ {c v}, R.Margin c v → Grid.Contact c v → ∀ {d}, ‖d-c‖ ≤ η*Grid.width v c → ∀ {y}, y ∈ J →
    ∀ N, ‖F (d,y)-terms H N (d,y)‖ ≤ major C (K*‖c‖) N

namespace Profile
variable (P : Profile R J F H) (hc : R.Margin c v) (hy : y ∈ J)
include hc

lemma at_center : ‖c-c‖ ≤ P.η*Grid.width v c := by
  rw [sub_self,norm_zero]; exact mul_nonneg P.pos.le hc.positive.le

def radius (P : Profile R J F H) (v : ℝ) := P.η*v/512

lemma radius_pos : 0 < P.radius v := div_pos (mul_pos P.pos hc.pos) (by norm_num)
lemma radius_cost : P.η*Grid.width v c/4 ≤ P.radius v := by
  unfold Grid.width radius
  linarith [mul_le_mul_of_nonneg_left hc.small.le (mul_nonneg P.pos.le hc.pos.le)]

variable (hd : ‖d-c‖ ≤ P.η/2*Grid.width v c)
include hd
lemma inside {z : ℂ} (hz : ‖z‖ ≤ P.radius v) : ‖d*(1+z)-c‖ ≤ P.η*Grid.width v c := by
  have ha := mul_le_mul_of_nonneg_right P.short hc.positive.le
  have hb := (hc.disc (d := d) (by linarith [hc.positive])).2.2
  rw [show d*(1+z)-c = (d-c)+d*z by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  have he := mul_le_mul hb hz (norm_nonneg _) (by positivity)
  unfold radius at he
  unfold Grid.width at hd ⊢
  linarith only [he,hd]

include hy
lemma disc : Taylor.Disc (tilt F (d,y)) (P.radius v) (P.C/(Grid.width v c)^P.degree) := by
  refine ⟨P.radius_pos hc,fun z hz => tilt_hol _ (P.disk hc (P.inside hc hd hz) hy).1,?_⟩
  exact fun z hz => (P.disk hc (P.inside hc hd hz) hy).2

lemma disc_error (hv : Grid.Contact c v) (N : ℕ) :
    Taylor.Disc (tilt F (d,y) - tilt (terms H N) (d,y)) (P.radius v) (major P.C (P.K*‖c‖) N) := by
  refine ⟨P.radius_pos hc,fun z hz => ((P.disc hc hy hd).hol z hz).sub (terms_hol _ _),?_⟩
  exact fun z hz => P.error hc hv (P.inside hc hd hz) hy N

end Profile
end Hilbert16.Transfer.Relative

module

public import Hilbert16.Transfer.Comparable.Motion
public import Hilbert16.Transfer.Comparable.Spectrum

@[expose] public section

/-! A principal clock and a released mismatch describe the
two-rate scalar transfer at a positive limiting slope. -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical

structure Comparable {r : Fin (n+1)} (V : L.View bg J r) {I : Type*} {M : Cluster.Letters I}
    (F : Cluster.Family M J) where
  D : V.Clock
  E : V.Clock
  ρ : ℝ
  rate : 0 < ρ
  R : Cluster.Rates F.A
  admits : F.Admits R

namespace Comparable
variable {r i : Fin (n+1)} {V : L.View bg J r} {I : Type*} {M : Cluster.Letters I} 
  {F : Cluster.Family M J} (P : Comparable V F)
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}

def Q := P.D.high r P.ρ
def Δ := P.E.low r
def slope (x : Point n Y) := P.Δ x / P.Q x
def coords (x : Point n Y) := ((P.slope x,P.Q x),x.2)
def value := F.endpt ∘ P.coords
def valid := {x : Point n Y | V.Good x ∧ (P.Δ = (fun x => P.E.a x.2) ∨ P.Δ x ≠ 0)}
def base (_P : Comparable V F) (y : Y) := F.coefficient [0] (0,y)
def coefficient (k : List Cluster.Charge) (x : Point n Y) := F.coefficient k (P.slope x,x.2)

def Safe (A : ℝ) := 0 < A ∧ P.D.mass/A < P.ρ/2 ∧ P.E.mass/A < P.ρ/(8*P.R.K) ∧
  ∀ j, Buffers A (extend (prev r).isLt (V.move j))

lemma safe : ∀ᶠ A in atTop, P.Safe A := by
  have h := eventually_all.mpr (fun j => eventually_buffers (extend (prev r).isLt (V.move j)))
  have h₁ := P.rate
  have h₂ := P.R.kpos
  filter_upwards [eventually_gt_atTop (0:ℝ),h,
    eventually_gt_atTop (P.D.mass/(P.ρ/2)),eventually_gt_atTop (P.E.mass/(P.ρ/(8*P.R.K)))] with A hA h hd he
  rw [div_lt_iff₀ (half_pos h₁)] at hd
  rw [div_lt_iff₀ (by positivity)] at he
  exact ⟨hA,(div_lt_iff₀ hA).mpr (by rwa [mul_comm]),(div_lt_iff₀ hA).mpr (by rwa [mul_comm]),h⟩

lemma coeff_hol {k : List Cluster.Charge} (hk : P.R.Legal k) (hf : Cluster.Flat k) {y : Y} (hy : y ∈ J) :
    AnalyticAt ℂ (F.coefficient k) (0,y) := by
  let G := (P.R.guard (Cluster.Rates.key k)).some
  exact P.admits.analytic G ((P.R.mem_cut _ _).mpr ⟨hk,hf,le_rfl⟩) _ ⟨Metric.mem_ball_self G.pos,hy⟩

lemma base_hol : AnalyticOnNhd ℂ P.base J := fun _ hy =>
  (P.coeff_hol P.R.legal_zero (by simp [Cluster.Flat]) hy).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl

variable (h : T.Inputs bg J K ord)
include h

lemma point_valid : ∀ᶠ x in T.points 0 (T.zone r), T.point ord x ∈ P.valid :=
  (V.good h).and (P.E.eventually_ne h)

lemma slope_zero : Tendsto (T.eval ord P.slope) (T.points 0 (T.zone r)) (𝓝 0) :=
  P.D.slope_tends P.E h P.rate.ne'

variable (hs : P.Safe A)
include hs

lemma lower : ∀ᶠ x in T.points 0 (T.zone r), P.ρ/2*T.re r x ≤ (T.eval ord P.Q x).re :=
  P.D.high_lower h hs.1 hs.2.1

lemma diverges : Tendsto (fun x => (T.eval ord P.Q x).re) (T.points 0 (T.zone r)) atTop :=
  tendsto_atTop_mono' _ (P.lower h hs) ((T.re_large r 0).const_mul_atTop (half_pos P.rate))

theorem region : ∀ᶠ x in T.points 0 (T.zone r), P.R.Zone (T.eval ord P.slope x) (T.eval ord P.Q x) := by
  have hp := P.R.pos
  have hk := P.R.kpos
  have hf := (P.D.high_domain h hs.1 (hs.2.1.trans (half_lt_self P.rate))).cone
  have ha := ((P.slope_zero h).norm.const_mul P.R.K).eventually_lt_const (by simp : P.R.K*‖(0:ℂ)‖ < 1/4)
  filter_upwards [P.lower h hs,(P.diverges h hs).eventually_gt_atTop 0,ha,P.E.low_real h hs.1 hs.2.2.1,
    hf.eventually_gt_atTop (16/F.A)] with x hv hn ha hd hg
  let z := T.eval ord P.Q x
  let c := T.eval ord P.slope x
  have hq : z ≠ 0 := fun he => by change 0 < z.re at hn; simp [he] at hn
  change 16/F.A < z.re/Real.log (2+‖z‖) at hg
  change P.R.Zone c z
  refine ⟨hn,ha,?_,?_⟩
  · rw [show c*z=T.eval ord P.Δ x from div_mul_cancel₀ _ hq]
    change |(T.eval ord P.Δ x).re| < _ at hd
    rw [div_mul_eq_mul_div,lt_div_iff₀ (by positivity)] at hd
    change _ ≤ z.re at hv
    linarith
  have hl := Real.log_pos (show 1 < 2+‖z‖ by linarith [norm_nonneg z])
  rw [div_lt_div_iff₀ hp hl] at hg
  have ht := Real.exp_lt_exp.mpr (show Real.log (2+‖z‖) < z.re*F.A/16 by linarith)
  rw [Real.exp_log (by positivity)] at ht
  linarith

end Comparable
end Hilbert16.Flags.Layout


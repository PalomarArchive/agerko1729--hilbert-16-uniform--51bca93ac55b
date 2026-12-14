module

public import Hilbert16.Interior.SectorMultipliers

@[expose] public section

/-! # Scale data for two separated additive clocks -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace Canvas
open Moving
variable {r i t : Fin (n+1)} (P : L.Canvas bg J) {V : Point n Y → ℂ}
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}

structure Pivots (L : Layout f l n) (r : Fin (n+1)) where
  high : L.dep r
  t : Fin (n+1)
  lt : t < r
  valid : t ≠ 0 → L.dep t
  full : logged L (L.coeff r-L.coeff t)
  u : ℝ
  small : 0 < u
  v : ℝ
  large : 0 < v

namespace Pivots
variable (D : Pivots L r) {s : ℝ}

theorem zero_coeff (L : Layout f l n) : L.coeff 0 = 0 := by
  have h : ¬L.dep 0 := fun h => (Fin.zero_le _).not_gt (L.child_lt h)
  ext j; simp [Layout.coeff,h]

abbrev gap := L.coeff r-L.coeff D.t
def clock (w : Point n Y) : ℂ := if D.t = 0 then 1 else w.1 D.t
def base (bg : Fin (n+1) → Y → ℂ) (y : Y) := if D.t = 0 then 0 else bg D.t y
def level (bg : Fin (n+1) → Y → ℂ) (y : Y) : ℂ := Real.log D.v-Real.log D.u+bg r y-D.base bg y
def height (bg : Fin (n+1) → Y → ℂ) (w : Point n Y) := linear D.gap w+D.level bg w.2
def ratio (bg : Fin (n+1) → Y → ℂ) (s : ℝ) (w : Point n Y) := Complex.exp (-(s:ℂ)*D.height bg w)

theorem log_hol (h : ∀ i,L.dep i → AnalyticOnNhd ℂ (bg i) J) : AnalyticOnNhd ℂ (D.level bg) J := by
  intro y hy
  have he : AnalyticAt ℂ (D.base bg) y := by
    unfold base
    split
    · exact analyticAt_const
    exact h _ (D.valid ‹_›) y hy
  exact (analyticAt_const.add (h _ D.high y hy)).sub he

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
theorem clock_eq {w : Point n Y} (hw : w ∈ L.proper bg) :
    D.clock w = Complex.exp (linear (L.coeff D.t) w + D.base bg w.2) := by
  by_cases he : D.t = 0
  · simp [clock,he,linear,zero_coeff,base]
  rw [clock,ite_eq_right he,base,ite_eq_right he]
  exact hw _ (D.valid he)

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
theorem height_re {w : Point n Y} (hw : w ∈ L.proper bg) :
    (D.height bg w).re = Real.log (D.v*‖w.1 r‖) - Real.log (D.u*‖D.clock w‖) := by
  rw [D.clock_eq hw,hw _ D.high,Complex.norm_exp,Complex.norm_exp,
    Real.log_mul D.large.ne' (Real.exp_ne_zero _),Real.log_mul D.small.ne' (Real.exp_ne_zero _)]
  simp only [height,gap,level,linear_sub,Real.log_exp,Complex.add_re,Complex.sub_re,Complex.ofReal_re]
  unfold linear; ring

theorem first [l.NeBot] : ∃ j < r, Head D.gap j ∧ L.child r ≤ max j D.t := by
  by_cases h : D.t = 0
  · refine ⟨L.child r,L.child_lt D.high,?_,le_max_left _ _⟩
    simpa only [gap,h,zero_coeff,sub_zero] using L.head_child D.high
  have ht := D.valid h
  obtain ⟨_,j,hj,hc⟩ := L.head_difference D.high ht D.lt
  refine ⟨j,hj.trans_lt (L.child_lt D.high),hc,?_⟩
  by_contra! he
  have ha := hc.2 _ ((le_max_left _ _).trans_lt he)
  rw [Pi.sub_apply,(L.head_child ht).2 _ ((L.child_lt ht).trans ((le_max_right _ _).trans_lt he)),sub_zero] at ha
  exact (L.coeff_pos D.high).ne' ha

def power [l.NeBot] (hs : 0 < s) (h : ∀ i,L.dep i → AnalyticOnNhd ℂ (bg i) J) (hp : P.Ready (s • D.gap))
    {u : Y → ℂ} (hu : AnalyticOnNhd ℂ u J) : P.Amplitude where
  c := s • D.gap
  j := D.first.choose
  head := ⟨mul_pos hs D.first.choose_spec.2.1.1,fun j hj => by simp [D.first.choose_spec.2.1.2 _ hj]⟩
  ready := hp
  unit y := Complex.exp (-(s:ℂ)*D.level bg y)*u y
  hol _ hy := (analyticAt_const.mul (D.log_hol h _ hy)).cexp.mul (hu _ hy)

lemma power_eq [l.NeBot] (hs : 0 < s) (h : ∀ i,L.dep i → AnalyticOnNhd ℂ (bg i) J) (hp : P.Ready (s • D.gap))
    {u : Y → ℂ} (hu : AnalyticOnNhd ℂ u J) (w : Point n Y) :
    (D.power P hs h hp hu).value w = D.ratio bg s w*u w.2 := by
  change Complex.exp (-linear (s • D.gap) w)*(Complex.exp (-(s:ℂ)*D.level bg w.2)*u w.2) = _
  rw [linear_smul,← mul_assoc,← Complex.exp_add,ratio,height]
  congr 2; ring

end Pivots
end Canvas
end Hilbert16.Flags.Layout

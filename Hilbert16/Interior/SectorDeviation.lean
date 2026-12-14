module

public import Hilbert16.Interior.SectorSite

@[expose] public section

/-! # Principal logarithms split into the scale height and analytic units -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace Canvas
open Moving Sector
variable {r i t : Fin (n+1)} (P : L.Canvas bg J) {V : L.View bg J r} {D : Pivots L r} {s : ℝ}
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}

namespace Gauge
open Interior Function Metric
variable {P} (G : Gauge D V) {a : Filter (Point n Y)} {b C : ℝ}

lemma right_mul {x y : ℂ} (hx : 0 < x.re) (hy : 0 < y.re) :
    Complex.log (x*y) = Complex.log x + Complex.log y := by
  refine Complex.log_mul (right_ne hx) (right_ne hy) ?_
  have hp := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl hx))
  have hq := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl hy))
  constructor <;> linarith

def slack (D : Pivots L r) (z : ℂ × ℂ) :=
  Complex.log z.2-Complex.log z.1 - (Real.log D.v - (Real.log D.u:ℂ))
def extra (w : Point n Y) := slack D (G.inner w,G.outer w)
def lift (y : Y) := slack D (G.centre y,D.v)
def jump (w : Point n Y) := Contour.diff (G.q w) (G.Q w)
def slow (s : ℝ) (w : Point n Y) := Complex.exp (-(s:ℂ)*G.jump w)
def unit (s : ℝ) (w : Point n Y) := Complex.exp (-(s:ℂ)*G.extra w)
def fixed (s : ℝ) (y : Y) := Complex.exp (-(s:ℂ)*G.lift y)
def residue (s : ℝ) (w : Point n Y) := G.slow s w*G.jump w
variable {G} {w : Point n Y}
theorem Plane.slow_one (h : G.Plane w) : G.slow 1 w = G.q w/G.Q w := by
  simp only [slow,jump,Contour.diff,Complex.ofReal_one,neg_one_mul,neg_sub,Complex.exp_sub,
    Complex.exp_log h.q_ne,Complex.exp_log h.Q_ne]

theorem Flight.height (h : G.Flight a) : ∀ᶠ w in a,G.jump w = D.height bg w + G.extra w := by
  have ho := (Complex.continuous_re.tendsto _).comp h.outer
  filter_upwards [h.plane,h.near,ho.eventually_const_lt D.large] with w hw hi hu
  have hv := right_near D.small (by linarith [D.small] : ‖G.inner w-(D.u:ℂ)‖ ≤ D.u/2)
  have ha : G.inner w * D.clock w = G.q w := div_mul_cancel₀ _ hw.lo_ne
  have hb : G.outer w * w.1 r = G.Q w := div_mul_cancel₀ _ hw.hi_ne
  rw [jump,Contour.diff,← ha,← hb,right_mul hv hw.left,right_mul hu hw.right,hw.eq,
    Contour.diff,Complex.log_ofReal_mul D.large hw.hi_ne,Complex.log_ofReal_mul D.small hw.lo_ne]
  unfold extra slack; ring

theorem Flight.weight (h : G.Flight a) (s : ℝ) : ∀ᶠ w in a,G.slow s w = D.ratio bg s w * G.unit s w := by
  filter_upwards [h.height] with w hw
  rw [slow,hw,mul_add,Complex.exp_add]; rfl

variable [l.NeBot] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] (G) (h : D.Book P s)
include h
theorem extra_normal : P.Normal G.extra r.isLt.le G.lift := by
  refine Normal.combine (G.inner_normal h) (G.outer_normal h) (F:=slack D) fun y hy => ?_
  have hv := right_near D.small ((G.centre_near hy).le.trans (by linarith [D.small]))
  exact (((analyticAt_clog (.inl D.large)).comp_of_eq analyticAt_snd rfl).sub
    ((analyticAt_clog (.inl hv)).comp_of_eq analyticAt_fst rfl)).sub analyticAt_const

theorem unit_normal : P.Normal (G.unit s) r.isLt.le (G.fixed s) :=
  Normal.combine (G.extra_normal h) (G.extra_normal h) (F:=fun z => Complex.exp (-(s:ℂ)*z.1))
    (fun _ _ => (analyticAt_const.mul analyticAt_fst).cexp)

variable (hs : 0 < s)
include hs
theorem slow_track : P.Track G.air (G.slow s) r.isLt.le 0 := by
  have hv := Normal.mul (D.ratio_normal P hs (fun _ _ => V.analytic _) h.slow) (G.unit_normal h)
  have hv' := hv.change (g':=0) id (fun _ => funext fun _ => by simp)
  exact (Normal.track hv').congr ((G.flight.weight s).mono fun _ hh => hh.symm)

theorem residue_track : P.Track G.air (G.residue s) r.isLt.le 0 := by
  have hl := D.log_normal P hs (fun _ _ => V.analytic _) h.slow h.logSlow
  have hr := D.ratio_normal P hs (fun _ _ => V.analytic _) h.slow
  have hv := Normal.mul (Normal.add hl (Normal.mul hr (G.extra_normal h))) (G.unit_normal h)
  have hv' := hv.change (g':=0) id (fun _ => funext fun _ => by simp)
  refine (Normal.track hv').congr ?_
  filter_upwards [G.flight.weight s,G.flight.height] with w hw hh
  simp only [Pi.mul_apply,Pi.add_apply,residue,hw,hh]
  ring

end Gauge
end Canvas
end Hilbert16.Flags.Layout

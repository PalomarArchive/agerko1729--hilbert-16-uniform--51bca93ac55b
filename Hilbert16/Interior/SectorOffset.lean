module

public import Hilbert16.Interior.SectorVanishing

@[expose] public section

/-! # Regular bounded correction of the outer position -/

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

def offset (w : Point n Y) := Contour.offset (G.q w) (G.delta w.2) (G.Q w)
def position (w : Point n Y) := Contour.loc (G.q w) (G.delta w.2) (G.Q w)
def stretch (s : ℝ) (w : Point n Y) := Complex.exp ((s:ℂ)*G.offset w)
def exit (w : Point n Y) := G.position w/w.1 r
def drift (s : ℝ) (w : Point n Y) := G.slow s w*Contour.diff (G.q w) (G.position w)

lemma exit_eq : G.exit = G.outer*G.stretch 1 := by
  ext w
  simp only [exit,position,Contour.loc,Pi.mul_apply,outer,stretch,Complex.ofReal_one,one_mul,offset]
  ring

lemma zero_mem : (0:ℂ × ℂ) ∈ closedBall 0 Contour.principal.r := mem_closedBall_self Contour.principal.pos.le
lemma regular : AnalyticAt ℂ Contour.principal.g 0 := Contour.principal.hol 0 zero_mem
lemma zero : Contour.principal.g 0 = 0 := Contour.principal.inner zero_mem rfl

variable {G}
theorem Plane.offset {w : Point n Y} (h : G.Plane w) : G.offset w =
    Contour.principal.g (G.delta w.2*G.slow 1 w,G.delta w.2*G.residue 1 w) := by
  rw [Gauge.offset,Contour.offset,Contour.input,Contour.ratio,Gauge.residue,h.slow_one,jump,mul_div_assoc,mul_assoc]

namespace Flight
variable (h : G.Flight a)
include h

theorem node : ∀ᶠ w in a,Contour.Node (G.q w) (G.delta w.2) (G.Q w) := by
  have he := h.small.norm
  rw [norm_zero] at he
  filter_upwards [h.plane,he.eventually_le_const (by norm_num : (0:ℝ)<10)] with w hw he
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr hw.Q_ne)] at he
  exact ⟨.inl hw.low,.inl hw.big,he,(G.small _ hw.ord).le⟩

theorem drift_eq (s : ℝ) : G.drift s =ᶠ[a] G.residue s + G.slow s*G.offset := by
  filter_upwards [h.plane,h.node] with w hw hn
  simp only [drift,position,Contour.diff,hn.logarithm hw.big.le,Pi.add_apply,Pi.mul_apply,Gauge.residue,jump,Gauge.offset]
  ring

theorem offset : Tendsto G.offset a (𝓝 0) := by
  have hi := (h.detune (h.slow zero_lt_one)).prodMk_nhds (h.detune (h.residue zero_lt_one))
  have hh := regular.continuousAt.tendsto.comp hi
  rw [zero] at hh
  exact hh.congr' (h.plane.mono fun _ hw => hw.offset.symm)

theorem stretch (s : ℝ) : Tendsto (G.stretch s) a (𝓝 1) := by
  have he := (h.offset.const_mul (s:ℂ)).cexp
  rwa [mul_zero,Complex.exp_zero] at he

theorem exit : Tendsto G.exit a (𝓝 (D.v:ℂ)) := by
  rw [G.exit_eq]
  have he := h.outer.mul (h.stretch 1)
  rwa [mul_one] at he

theorem drift (hs : 0 < s) : Tendsto (G.drift s) a (𝓝 0) := by
  have hu := (h.residue hs).add ((h.slow hs).mul h.offset)
  rw [zero_mul,add_zero] at hu
  exact hu.congr' (h.drift_eq s).symm

end Flight
end Gauge
end Canvas
end Hilbert16.Flags.Layout

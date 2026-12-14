module

public import Hilbert16.Flags.DependentTangent

@[expose] public section

/-! Differentiating along a real line in the independent
coordinates. This also gives a directional derivative at
a lateral endpoint where complex neighbourhoods may meet
two distinct determinations. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
variable {ι : Type} {l : Filter ι}

open Layout Transfer
variable {α Y : Type} {m : Filter α} {f : Frame α} {n q : ℕ}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y]
    (L : Layout f m n) (bg : Fin (n+1) → Y → ℂ) (v : Point n Y)
    (F : Point n Y → ℂ) (p : Point n Y)

def sense := deriv (fun t : ℝ => F (L.rebuild bg (p + t • v))) 0

def line (t : ℝ) := L.rebuild bg (p+t • v)

omit [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y] in
theorem line_zero (h : L.Balanced bg p) : line L bg v p 0 = p := by simp [line,h.fixed]

omit [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y] in
theorem sense_zero : sense L bg v 0 = 0 := by ext; simp [sense]

theorem line_derivative (h : L.Balanced bg p) (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) p.2) :
    HasDerivAt (line L bg v p) (L.lifted bg v p) 0 := by
  have ha : HasDerivAt (fun s : ℝ => p+s • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add p
  have hh := (L.rebuild_analytic bg (w:=p) hg).differentiableAt.hasFDerivAt.restrictScalars ℝ
  have he : ((fderiv ℂ (L.rebuild bg) p).restrictScalars ℝ) v = L.lifted bg v p := by
    change (fderiv ℂ (L.rebuild bg) p) v = _
    rw [L.rebuild_flow bg v hg,h.fixed]
  rw [← he]
  exact hh.comp_hasDerivAt_of_eq 0 ha (by simp)

theorem sense_hol (h : L.Balanced bg p) (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) p.2)
    (ha : DifferentiableAt ℂ F p) : sense L bg v F p = L.forced bg v F p := by
  exact ((ha.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0
    (line_derivative L bg v p h hg) (line_zero L bg v p h).symm).deriv


end Hilbert16.Flags.Response

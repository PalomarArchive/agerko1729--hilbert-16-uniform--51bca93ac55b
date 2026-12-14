module

public import Hilbert16.Flags.DependentPoint
public import Hilbert16.Flags.ActiveAverage

@[expose] public section

/-! A frozen row keeps the cutoff parameters constant while
taking holomorphic derivatives in the active coordinates.
Its jet error is measured at the actual input. -/

noncomputable section
open Function Filter Set Topology Complex
open scoped Classical
namespace Hilbert16.Flags.Layout
open Transfer Complexify
variable {α β ι Y : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  (L : Layout f l n)

def lowerPoint (i : Fin (n+1)) (z : Point n Y) : Point n Y :=
  (fun j => if j ≤ i then z.1 j else 0,z.2)

def compensated (j : Fin (n+1)) (s : Option (Fin (n+1))) (z : Point n Y) :=
  ‖z.1 j‖ * s.elim 1 (fun k => (z.1 k).re / ‖z.1 k‖)

inductive JetDamped (i : Fin (n+1)) (z : Point n Y) (r : ℝ) : ℝ → Prop
  | zero : JetDamped i z r 0
  | cutoff (j : Fin (n+1)) (s : Option (Fin (n+1))) (dep : L.dep j)
      (ahead : i < j) (lead : L.child j ≤ i) (secondary : ∀ k ∈ s,k ≤ i)
      {v : ℝ} (bound : v ≤ Real.exp (-r * compensated j s z)) : JetDamped i z r v

def costHeight (i : Fin (n+1)) (x : ℂ) := if i = Fin.last n then 0 else Real.log (1+|x.im|⁻¹)
def jetPrice (i : Fin (n+1)) (z : Point n Y) (t : ℂ) (C : ℝ) :=
  C*(1+costHeight i t/(1+(z.1 i).re))

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]

def jetSize (N : ℕ) (F : Point n Y → ℂ) (z : Point n Y) :=
  ∑ k ∈ Finset.range (N+1),‖iteratedFDeriv ℝ k F z‖

structure RowFormula (n : ℕ) (Y : Type) where
  live : Point n Y → ℂ
  frozen : Point n Y → Point n Y → ℂ

structure FrozenAt (bg : Fin (n+1) → Y → ℂ) (i : Fin (n+1))
    (F : Point n Y → ℂ) (S : RowFormula n Y) (N : ℕ) (r C : ℝ) (z : Point n Y) : Prop where
  reads : ∀ᶠ w in 𝓝 (lowerPoint i z),∀ v,L.Balanced bg v → lowerPoint i v = w → F v = S.live w
  smooth : ContDiffAt ℝ N S.live (lowerPoint i z)
  hol : AnalyticAt ℂ (S.frozen z) (lowerPoint i z)
  agrees : S.live (lowerPoint i z) = S.frozen z (lowerPoint i z)
  growth : jetSize N S.live (lowerPoint i z) ≤ Real.exp (C*(1+(z.1 i).re))
  error : L.JetDamped i z r (jetSize N (S.live-S.frozen z) (lowerPoint i z))


end Hilbert16.Flags.Layout


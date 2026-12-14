module

public import Hilbert16.Transfer.Freeze.Halo
public import Hilbert16.Transfer.Gevrey.ExpJets

@[expose] public section

/-! On a holomorphic row the live and frozen functions can coincide.
A bound on the surrounding balls controls the required real jets. -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Layout
open Transfer AnalyticSeries
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p)
  {ord : β × ℂ → Y} {i : Fin (n+1)} {e M : ℝ} {bg : Fin (n+1) → Y → ℂ}
  {F G : Point n Y → ℂ}

def RowFormula.holo (G : Point n Y → ℂ) : RowFormula n Y := ⟨G,fun _ => G⟩

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]

namespace Moving
omit [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] in
lemma halo_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {Q : Point n Y → X} {R : β × ℂ → ℝ}
    (hh : ∀ᶠ v in T.halo ord i e, AnalyticAt ℂ Q v.2 ∧ ‖Q v.2‖ ≤ R v.1) :
    ∀ᶠ x in T.points 0 (T.active i e), Bound Q (lowerPoint i (T.point ord x)) (Real.exp (-T.re i x)) (R x) := by
  filter_upwards [(T.halo_iff _ _ _).mp hh] with x hx
  exact ⟨fun _ h => (hx _ h).1,fun _ h => (hx _ h).2⟩

omit [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] in
lemma halo_nhds {P : Ambient β Y n → Prop} (hh : ∀ᶠ v in T.halo ord i e, P v) :
    ∀ᶠ x in T.points 0 (T.active i e), ∀ᶠ w in 𝓝 (lowerPoint i (T.point ord x)), P (x,w) := by
  filter_upwards [(T.halo_iff _ _ _).mp hh] with x hx
  filter_upwards [closedBall_mem_nhds _ (Real.exp_pos (-T.re i x))] with w hw using hx w hw

theorem freeze_hol
    (hr : ∀ᶠ v in T.halo ord i e, ∀ w, L.Balanced bg w → lowerPoint i w = v.2 → F w = G v.2)
    (hh : ∀ᶠ v in T.halo ord i e, AnalyticAt ℂ G v.2 ∧ ‖G v.2‖ ≤ Real.exp (M*(1+T.re i v.1))) (N : ℕ) :
    ∃ r > 0, ∃ C, ∀ᶠ x in T.points 0 (T.active i e), L.FrozenAt bg i F (.holo G) N r C (T.point ord x) := by
  refine ⟨1,one_pos,|(N:ℝ)+1|+N*(N+1+1)+M,?_⟩
  filter_upwards [T.halo_nhds hr,T.halo_bound (R := fun x => Real.exp (M*(1+T.re i x))) hh,
    ((T.re_large i 0).eventually_ge_atTop 0).filter_mono (T.active_zone i e 0)] with x hr hb hp
  have ha := hb.hol _ (mem_closedBall_self (Real.exp_pos _).le)
  refine ⟨hr,ha.restrictScalars.contDiffAt,ha,rfl,?_,?_⟩
  · exact hb.exp_sum (M := M) (X := 1+T.re i x) zero_le_one (by linarith) (Real.exp_le_exp.mpr (by linarith)) N
  change L.JetDamped _ _ _ (jetSize N (G-G) _)
  rw [sub_self]
  simpa [jetSize] using JetDamped.zero (L := L) (i := i) (z := T.point ord x) (r := 1)

end Moving
end Hilbert16.Flags.Layout

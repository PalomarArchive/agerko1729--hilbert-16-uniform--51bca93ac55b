module

public import Hilbert16.Interior.LinkActionPath

@[expose] public section

/-! # Annular trajectories on the corrected interval -/

noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Action
open Dulac Hilbert16.Interior.Additive
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {m n : ℕ}
    (S : Profile m) (E : Profile n) (β : Amplitudes n)
    {K : Set Q} {f : KernelArg (Q × Amplitudes m) n → ℝ} {r : ℝ}

abbrev Wide (Q : Type) (m n : ℕ) := Point (Q × Amplitudes m) n

def slowH (x : Wide Q m n) := values S true (weights S true) x.1.1.2 (Y x)
def fastH (x : Wide Q m n) (t : ℝ) := values E true β ((four E).val x.1.2.1 (length x.1.2.2) t) (Y x) t

structure GoodH (f : KernelArg (Q × Amplitudes m) n → ℝ) (r : ℝ) (x : Wide Q m n) : Prop where
  path : Path ((Annulus.kernel S E β).field f) (layers S E β f) (pathH S E β f) r x
  slow : ∀ t ∈ Time, ‖slowH S x t‖ ≤ r
  fast : ∀ t ∈ Time, ‖fastH E β x t‖ ≤ r

theorem goodH [CompleteSpace Q] (G : Envelope f (Annulus.range K r) r r E) {x : Wide Q m n}
    (hl : lower x.1.2.2 < corrected x.1.2.2) (ha : Annulus.At S E β G x.1) (hz : |x.2| ≤ G.cap) :
    GoodH S E β f r x := by
  have h : Strict x.1.2.2 := ⟨ha.corner,hl⟩
  obtain ⟨hv,hb,_⟩ := ha.solve hz
  have hs t (ht : t ∈ Time) : ‖slowH S x t‖ ≤ r := by
    rw [slowH,Y,← h.slow_eq S _ ht.1]
    exact h.toCorner.powers_bound S (h.in_lift ht) ha.slow
  have hf t (ht : t ∈ Time) : ‖fastH E β x t‖ ≤ r := by
    rw [fastH,Y,← h.quick_eq E β _ ht.1,← h.line_point t]
    exact (G.controls (h.toCorner.quick_bound E β (h.in_line ht) ha.fast ha.slope)).trans
      (G.size_bound h.width_pos.le (h.in_line ht))
  have hh t (ht : t ∈ Time) := (hb _ (h.in_line ht)).le
  obtain ⟨h₀,h₁⟩ := limitsH S E β f h hv
  refine ⟨⟨h,hv,hh,⟨h₀,fun t ht => ⟨motionH S E β f h hv ht,?_⟩⟩,h₁⟩,hs,hf⟩
  have hg a (ha' : ‖a‖ ≤ r) := G.analytic ((x.1.1.1,slowH S x t),a,pathH S E β f x t)
    ⟨⟨ha.inside,mem_closedBall_zero_iff.mpr (hs _ ht)⟩,mem_closedBall_zero_iff.mpr ha',abs_le.mp (hh _ ht)⟩
  exact analytic_layers E S β h.region ht (hg _ (hf _ ht)) (hg 0 (by simpa using G.radius.le))

end Hilbert16.Interior.Links.Action


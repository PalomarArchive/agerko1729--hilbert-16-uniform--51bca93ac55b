module

public import Hilbert16.Interior.SceneActionLabel

@[expose] public section

/-! # Splitting large and bounded gains at a simple limiting root -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Diagonal Dulac

variable {d : ℕ} {U : Generic (RegularField d)} {t z : Point (RegularField d) → ℝ}

variable {m : ℕ} {A : Field U m} {N : A.Node} (B : Packet U A.baseGain A.coeffs N.coeffs)

theorem Packet.root (h : A.trueFor RegularField.V) (hz : B.kernel ((B.D.point,0),N.y) = 0)
    (hs : Root.slope B.kernel ((B.D.point,0),N.y) ≠ 0) : covered U := by
  obtain ⟨b,H⟩ := B.frame h
  obtain ⟨D⟩ := Root.normalize B.D.exponents B.weight B.analytic_kernel hz hs
  have ht := (B.clock.log_deriv.and A.state.differential).mono fun _ h => And.intro h.1.1 h.2.1
  let g := Action.gain B.weight B.amplitude B.clock.log
  have hv : Track U g := (Track.parameter U B.amplitude).mul (B.clock.track_exp B.weight)
  have hp : ∀ᶠ x in U.tested, 0 < g x := B.positive.mono fun _ h => mul_pos h (Real.exp_pos _)
  have he := (B.equation h).mono fun _ h => h.2
  have hf := A.state.track.lift N.state_limit
  by_cases hl : B.weight = 0
  · exact Damping.cover D H (a := B.D.initial) B.D.current_limit hf ht
      (fun _ => B.D.weight_ne _) B.positive hl he
  rcases hv.trichotomy hp with hz|hbig|⟨L,_,hL⟩
  · exact B.ordinary h (.inr ⟨hl,0,hz⟩)
  · obtain ⟨W⟩ := Action.exists_data D.clock U B.D.initial B.amplitude B.clock.log hl B.D.current_limit B.positive hbig
    exact ActionRoot.cover D W (fun _ => B.D.weight_ne _) H hf ht he
  exact B.ordinary h (.inr ⟨hl,L,hL⟩)

theorem Regular.covered (W : Regular U RegularField.V) : covered U := by
  obtain ⟨B⟩ := W.node.packet
  by_cases h : B.kernel ((B.D.point,0),W.node.y) = 0
  · exact B.root W.motion h ((B.regular_kernel W.simple).resolve_left (not_not.mpr h))
  exact B.nonvanishing W.motion h

theorem partition_of_monomial {d : ℕ}
    (h : ∀ U : Generic (RegularField d), Monomial U RegularField.V → covered U) :
    ∃ P : FiniteSpace, Nonempty (Partition d P.X) := by
  refine partition_of_local fun U => ?_
  rcases classify U with h₀|h₀|h₀
  · exact h₀.elim Stationary.covered
  · exact h₀.elim Regular.covered
  exact h₀.elim (h U)

end Hilbert16.Interior.Scene

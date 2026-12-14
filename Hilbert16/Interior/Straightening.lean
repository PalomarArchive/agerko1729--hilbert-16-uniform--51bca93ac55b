module

public import Hilbert16.Interior.Resonance
public import Hilbert16.Interior.MovingRoot

@[expose] public section

/-!
# Straightening the root and the clock together

The force of the moving root is retained. For weight zero
the multiplier R in the force can be supplied independently
in the transfer system. The force is zero at zero profiles
on the full independent product of states and multipliers.
-/

namespace Hilbert16.Interior.Root

open Set Filter Function Diagonal
open scoped Topology

noncomputable section

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ}
  {r : Fin n → ℚ} {l : ℚ} {f : Space P n × ℝ → ℝ} {p : P} {z₀ : ℝ}

structure Normal (r : Fin n → ℚ) (l : ℚ) (f : Space P n × ℝ → ℝ) (p : P) (z₀ : ℝ) where
  root : Change f (p,0) z₀
  clock : Correction r l root.b p

theorem normalize [CompleteSpace P] (r : Fin n → ℚ) (l : ℚ)
    (ha : AnalyticAt ℝ f ((p,0),z₀)) (h₀ : f ((p,0),z₀) = 0) (hn : slope f ((p,0),z₀) ≠ 0) :
    Nonempty (Normal r l f p z₀) := by
  obtain ⟨D⟩ := linearize ha h₀ hn
  obtain ⟨C⟩ := correction r l D.hb D.simple
  exact ⟨⟨D,C⟩⟩

namespace Normal

variable (A : Normal r l f p z₀)

def force (w : Space P n × ℝ) :=
  A.root.force (vector r) (A.clock.inv w.1,w.2) / A.root.b (A.clock.inv w.1)

def independent (w : (Space P n × ℝ) × ℝ) := A.force w.1 * w.2

def coupled (w : Space P n × ℝ) := A.force w * A.clock.unit (A.clock.inv w.1)

theorem analytic_force : AnalyticAt ℝ A.force ((p,0),0) := by
  have hi : AnalyticAt ℝ (fun w : Space P n × ℝ => A.clock.inv w.1) ((p,0),0) :=
    A.clock.analytic_inv.comp_of_eq analyticAt_fst rfl
  have hg := A.root.analytic_force (vector r) (analytic_vector r (p,0))
  exact (hg.comp_of_eq (hi.prod analyticAt_snd) (Prod.ext A.clock.anchor rfl)).div
    (A.root.hb.comp_of_eq hi A.clock.anchor) (by simpa [A.clock.anchor] using A.root.simple)

theorem analytic_independent (u : ℝ) : AnalyticAt ℝ A.independent (((p,0),0),u) :=
  (A.analytic_force.comp_of_eq analyticAt_fst rfl).mul analyticAt_snd

theorem analytic_coupled : AnalyticAt ℝ A.coupled ((p,0),0) :=
  A.analytic_force.mul ((A.clock.analytic_unit.comp_of_eq A.clock.analytic_inv A.clock.anchor
    ).comp_of_eq analyticAt_fst rfl)

theorem zero : ∀ᶠ a in 𝓝 p, ∀ v u, A.independent (((a,0),v),u) = 0 ∧ A.coupled ((a,0),v) = 0 := by
  have ht : Tendsto (fun a : P => (a,0)) (𝓝 p) (𝓝 ((p,0):Space P n)) :=
    continuousAt_id.prodMk continuousAt_const
  filter_upwards [ht.eventually A.clock.left] with a ha v u
  rw [warp_zero] at ha
  simp [independent,coupled,force,ha,A.root.force_zero (vector r) (vector_zero r a)]

def coordinates (w : Space P n × ℝ) := (warp r A.clock.g w.1,A.root.ψ w)

structure At (w : Space P n × ℝ) : Prop where
  regular : A.clock.At w.1
  analytic : AnalyticAt ℝ A.root.ψ w
  force_eq : A.coupled (A.coordinates w) = A.independent (A.coordinates w,A.clock.unit w.1)
  velocity : ∀ a : ℝ,
    fderiv ℝ A.root.ψ w (vector r w.1,a*f w) =
      A.clock.rate w.1 * (a*A.clock.unit w.1*A.root.ψ w + A.coupled (A.coordinates w))

theorem near : ∀ᶠ w in 𝓝 ((p,0),z₀), A.At w := by
  filter_upwards [A.root.hψ.eventually_analyticAt,A.root.transport (vector r),
    continuousAt_fst.tendsto.eventually A.clock.near] with w ha ht hc
  refine ⟨hc,ha,by simp [coupled,independent,coordinates,hc.left],fun a => ?_⟩
  have hs := hc.positive.ne'
  have hn := hc.nonzero
  rw [ht a]
  simp only [coupled,coordinates,force,hc.left,hc.factor]
  field_simp

def state (x : Space P n) (y : ℝ → ℝ) (t : ℝ) := A.root.ψ (monomials r x t,y t)

theorem motion {x : Space P n} {y : ℝ → ℝ} {t a : ℝ}
    (h : A.At (monomials r x t,y t)) (hd : HasDerivAt y (a*f (monomials r x t,y t)) t) :
    HasDerivAt (A.state x y) (A.clock.rate (monomials r x t) *
      (a*A.clock.unit (monomials r x t)*A.state x y t +
        A.coupled (monomials r x (A.clock.time x t),A.state x y t))) t := by
  have hh := h.analytic.differentiableAt.hasFDerivAt.comp_hasDerivAt t ((monomial_deriv r x t).prodMk hd)
  rw [h.velocity a] at hh
  simp only [coordinates,warp_monomials] at hh
  exact hh

end Normal
end
end Hilbert16.Interior.Root

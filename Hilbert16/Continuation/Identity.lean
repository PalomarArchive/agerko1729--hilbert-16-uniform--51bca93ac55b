module

public import Hilbert16.Continuation.Quasianalytic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

@[expose] public section

/-!
# Vanishing on a full neighbourhood of an anchor (§§8.38, 8.88)

A different budget, starting point and complex domain may be
used for every independent derivative. No intersection of a
countable family of real neighbourhoods is taken.
-/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Continuation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x : E}

def diagonal (f : E → ℝ) (n : ℕ) (v : E) (x : E) :=
  iteratedFDeriv ℝ n f x (fun _ => v)

theorem zero_germ (hf : AnalyticAt ℝ f x) (h : ∀ n v, diagonal f n v x = 0) :
    f =ᶠ[𝓝 x] 0 := by
  obtain ⟨p,r,hr⟩ := hf
  filter_upwards [Metric.eball_mem_nhds x hr.r_pos] with y hy
  have hv : y-x ∈ Metric.eball 0 r := by simpa [Metric.mem_eball,edist_eq_enorm_sub] using hy
  have hs := hr.hasSum_iteratedFDeriv hv
  unfold diagonal at h
  simp only [h,smul_zero,add_sub_cancel] at hs
  exact hs.unique hasSum_zero

/-- Certificate for the continuation of one scalar on a single
real path. The real interval may extend to the left of the
complex domain. -/
structure VanishingTest (g : ℝ → ℝ) where
  Node : Type
  Coeff : Type
  [zeros : Zero Coeff]
  chart : Expansion.Chart Node Coeff
  orders : chart.AllOrders
  root : Node
  array : chart.ZeroAt root
  setting : Maximum.Setting
  hol : DifferentiableOn ℂ setting.G setting.Ω
  noDefects : setting.q = 0
  connected : IsPreconnected setting.Ω
  matchRay : ∀ᶠ u : ℝ in atTop, (u:ℂ) ∈ setting.Ω ∧ setting.G u = g u
  scale : ∀ᶠ u : ℝ in atTop, setting.G u = (chart.level root).G u ∧
    (setting.L u).re ≤ (chart.level root).scale u + 1
  edge : ℝ
  nonneg : 0 ≤ edge
  boundary : ∀ w ∈ frontier setting.Ω, (setting.L w).re ≤ edge
  inner : ∃ z ∈ setting.Ω, edge < (setting.L z).re

attribute [instance] VanishingTest.zeros

theorem VanishingTest.tail {g : ℝ → ℝ} (H : VanishingTest g) : ∀ᶠ u in atTop, g u = 0 := by
  have hz := H.chart.root_zero H.orders H.array H.setting H.hol H.noDefects H.connected
    H.scale H.nonneg H.boundary H.inner
  filter_upwards [H.matchRay] with u hu
  exact Complex.ofReal_eq_zero.mp (hu.2.symm.trans (hz hu.1))

/-- Joint analyticity of the equation on the input domain is
enough to continue the independent derivatives along the path. -/
theorem identity_of_tests {D : Set E} {I : Set ℝ} {γ : ℝ → E} {t : ℝ}
    (ho : IsOpen D) (hf : AnalyticOnNhd ℝ f D)
    (hc : IsPreconnected I) (hI : I ∈ atTop) (ht : t ∈ I)
    (hp : MapsTo γ I D) (ha : AnalyticOnNhd ℝ γ I)
    (h : ∀ n v, Nonempty (VanishingTest (diagonal f n v ∘ γ))) :
    f =ᶠ[𝓝 (γ t)] 0 ∧ EqOn f (fun _ => 0) (connectedComponentIn D (γ t)) := by
  have hx := hp ht
  have hz : f =ᶠ[𝓝 (γ t)] 0 := by
    apply zero_germ (hf _ hx)
    intro n v
    obtain ⟨H⟩ := h n v
    have hd : AnalyticOnNhd ℝ (diagonal f n v ∘ γ) I := by
      intro u hu
      have hh := ((hf.iteratedFDeriv_of_isOpen ho n) _ (hp hu)).comp (ha u hu)
      exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) ℝ (fun _ => v)).analyticAt _).comp hh
    exact zero_on_interval hc hI hd H.tail ht
  refine ⟨hz,?_⟩
  exact (hf.mono (connectedComponentIn_subset _ _)).eqOn_of_preconnected_of_eventuallyEq
    (fun _ _ => analyticAt_const) isPreconnected_connectedComponentIn (mem_connectedComponentIn hx) hz

end Hilbert16.Continuation

module

public import Hilbert16.Insertion.Program

@[expose] public section

/-! Ambient projection, exact hits and scale identities for a
program. Only the ordinary part of the map may be nonlinear. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X Y Z : Vertex K} {σ τ : ℕ → ℕ} {g : Y.points → X.points}
  {p : Z.points → Y.points}

structure Path (X Y : Vertex K) (σ : ℕ → ℕ) (g : Y.points → X.points) where
  inc : StrictMono σ
  hit : ∀ᶠ i in atTop, g (Y.box.atHit i) = X.box.atHit (σ i)
  goes : Tendsto g Y.box.ranges X.box.ranges
  smooth : ∀ᶠ z in Y.box.ranges, AnalyticAt ℝ g z
  slots : Slots X.system Y.system
  widths : Set (Space Y.system.f → ℝ)
  tower : SlotTower slots widths
  square : slots.old ∘ Y.graph.push =ᶠ[Y.box.nearby] X.graph.push ∘ g

namespace Path
variable (h : Path X Y σ g) (k : Path Y Z τ p)
include h

theorem near : Tendsto g Y.box.nearby X.box.nearby :=
  Box.nearby_map h.goes (h.smooth.mono fun _ h => h.continuousAt)

theorem exact_weight (a : Exponent X.chart.n) :
    ∃ b : Exponent Y.chart.n, X.chart.W.monomial a ∘ g =ᶠ[Y.box.nearby] Y.chart.W.monomial b := by
  obtain ⟨b,hb⟩ := h.slots.mono a
  refine ⟨b,?_⟩
  change X.graph.W.monomial a ∘ g =ᶠ[Y.box.nearby] Y.graph.W.monomial b
  rw [X.graph.mono,Y.graph.mono,← hb]
  exact h.square.symm.fun_comp _

theorem reads : ReadsDivisors X.chart Y.chart g σ := by
  refine ⟨h.inc,h.hit,h.goes,h.near,fun a => ?_⟩
  obtain ⟨b,hb⟩ := h.exact_weight a
  exact (JointFactor.weight b).congr (hb.symm.filter_mono Y.box.ranges_le_nearby)

def append : Path X Z (σ ∘ τ) (g ∘ p) where
  inc := h.inc.comp k.inc
  hit := (k.hit.and (k.inc.tendsto_atTop.eventually h.hit)).mono fun _ hx => (congrArg g hx.1).trans hx.2
  goes := h.goes.comp k.goes
  smooth := ((k.goes.eventually h.smooth).and k.smooth).mono fun _ ht => ht.1.comp ht.2
  slots := h.slots.append k.slots
  widths := k.slots.extended h.widths k.widths
  tower := h.tower.append k.tower
  square := (k.square.fun_comp h.slots.old).trans (k.near.eventually h.square)

def germ {q : Y.points → X.points} (he : g =ᶠ[Y.box.nearby] q) : Path X Y σ q where
  inc := h.inc
  hit := ((Y.box.hits.eventually (he.filter_mono Y.box.ranges_le_nearby)).and h.hit).mono fun _ hv => hv.1.symm.trans hv.2
  goes := h.goes.congr' (he.filter_mono Y.box.ranges_le_nearby)
  smooth := (h.smooth.and (eventually_bind.mp he)).mono fun _ ht => ht.1.congr ht.2
  slots := h.slots
  widths := h.widths
  tower := h.tower
  square := h.square.trans (he.fun_comp X.graph.push)

end Path
end Hilbert16.Insertion

module

public import Hilbert16.Insertion.ExecutionRow
public import Hilbert16.Insertion.ProgramLift

@[expose] public section

/-! A normalised row at the displaced hits is admissible in
the program and admits a regular root on the whole new chart. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {V E T : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup T] [NormedSpace ℝ T]

namespace Workspace.Setup
variable {K : GraphRules} {B Y : Vertex K} {α : Type} {D : System α} {W : Workspace B D}
  (M : W.Setup Y) (N : HitFloor) (ξ : ℕ → Y.points) (F : W.Inputs → E) (G : Y.points → E) (U : Y.fields)

variable {M N ξ F G U} {p : X D.f × V → W.Ord} {x : ℕ → X D.f × T} {b : ℝ}
  {A : Split V T} {t : X D.f × T → ℝ} (s : M.Execution N ξ G U p (A.plan t ∘ x) b)
  {a : Exponent (D.n+1)} {u : E →L[ℝ] ℝ}
  (hx : M.project ∘ ξ =ᶠ[atTop] W.trace p ∘ A.plan t ∘ x)
  (hr : A.Regular x (W.row F u a ∘ W.trace p) t)
namespace Execution


abbrev actual (u : E →L[ℝ] ℝ) (g : Y.box.Scalar) := ((u ∘ G)/g) ∘ s.Q.forward

variable (h : M.Matches N ξ F G U b) {g : Y.box.Scalar} (hg : g ∈ U) (hd : Divisor Y.chart N g)

include h hg hd in
theorem admissible : Calculated s.Q.Z.chart N (pulled U s.Q.forward) (s.actual u g) := by
  have h₁ : Calculated s.Q.Z.chart N (pulled U s.Q.forward) ((u ∘ G) ∘ s.Q.forward) := .input ⟨_,h.row u,rfl⟩
  have h₂ : Calculated s.Q.Z.chart N (pulled U s.Q.forward) (g ∘ s.Q.forward) := .input ⟨g,hg,rfl⟩
  change Calculated s.Q.Z.chart N (pulled U s.Q.forward) (((u ∘ G) ∘ s.Q.forward)/(g ∘ s.Q.forward))
  rw [div_eq_mul_inv]
  exact h₁.mul (h₂.inv (s.path.reads.pull hd N.visible_r))

include h in
theorem row_zero : ∀ᶠ i in atTop, s.actual u g (s.Q.Z.box.atHit i) = 0 := by
  filter_upwards [s.path.path.choose.hit,h.zero] with i hi hz
  change u (G (s.Q.forward (s.Q.Z.box.atHit i))) / g (s.Q.forward (s.Q.Z.box.atHit i)) = 0
  rw [hi,id_eq,hz,map_zero,zero_div]

variable (w : K.WidthRules) (d : K.Differential) (m : K.Parameters)
include h hg hd w d m in
theorem actual_signed : K.Signed s.Q.Z.chart (s.actual u g) :=
  (s.admissible h hg hd).signed d w (.intro s.Q.Z.graph s.Q.Z.good (K.algebra s.Q.Z.chart).zero_mem)
    (fun f hf => .intro s.Q.Z.graph s.Q.Z.good (s.path.available d w m h.fields f hf))

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ T] {c : ℝ} (hc : 0 < c)
  (hj : ∀ k, Implicit.Jets atTop (clock N) c s.point s.Q.Z.box.atHit k (s.ideal F u a) (s.actual u g))

include hx hr h hg hd w d m hc hj in
theorem find_root : ∃ (C : s.stage.Simple (s.actual u g)) (H : StateGraph s.Q.Z.system s.stage.rest),
    K.good H ∧ K.Section s.Q.Z.graph H C ∧ H.push =ᶠ[s.stage.rest.nearby] s.Q.Z.graph.push ∘ ZeroGraph.embed C := by
  have hf := s.core hx hr
  have hb := sample_bound (time N) hc hj (fun k v => hf.axial_bound (0,v) k)
  obtain ⟨r,hr',ht⟩ := (s.regular hx hr).slope
  apply sample_simple w (s.actual_signed h hg hd w d m).mem hb (s.row_zero h) hr'
  apply sample_limit (time N) hc hj
  refine ht.congr' ?_
  filter_upwards [s.aligned_stage hx,tendsto_map.eventually hf.analytic] with i hi hi'
  change Scales.diff (s.ideal F u a) (0,s.stage.dir) ((s.stage.plan s.timeRef ∘ s.target) i) = _
  rw [hi,axial_diff (hi'.eventually_analyticAt.mono fun _ he => he.differentiableAt) _ 0,axial_zero]

end Execution
end Workspace.Setup

end Hilbert16.Insertion

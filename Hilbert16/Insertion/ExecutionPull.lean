module

public import Hilbert16.Insertion.ExecutionRoot

@[expose] public section

/-! Transport the jet estimates through the matched root, including
the derivatives of any additional defining fields. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {V E T : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]

namespace Workspace.Setup
variable {K : GraphRules} {B Y : Vertex K} {α : Type} {D : System α} {W : Workspace B D}
  (M : W.Setup Y) (N : HitFloor) (ξ : ℕ → Y.points) (F : W.Inputs → E) (G : Y.points → E) (U : Y.fields)

variable {M N ξ F G U} {p : X D.f × V → W.Ord} {x : ℕ → X D.f × T} {b : ℝ}
  {A : Split V T} {t : X D.f × T → ℝ} (s : M.Execution N ξ G U p (A.plan t ∘ x) b)
  {a : Exponent (D.n+1)} {u : E →L[ℝ] ℝ}
  (hx : M.project ∘ ξ =ᶠ[atTop] W.trace p ∘ A.plan t ∘ x)
  (hr : A.Regular x (W.row F u a ∘ W.trace p) t)
namespace Execution


variable {g : Y.box.Scalar} {c : ℝ} (hc : c ≤ b)
  (hj : ∀ k, Implicit.Jets atTop (clock N) c s.point s.Q.Z.box.atHit k (s.ideal F u a) (s.actual u g))
  (C : s.stage.Simple (s.actual u g)) (hg : K.Signed s.Q.Z.chart (s.actual u g))
  (ht : s.stage.RootGraph (s.actual u g) (ZeroGraph.central C))
  (hz : ∀ᶠ i in atTop, s.actual u g (s.Q.Z.box.atHit i) = 0)

include hx hr hc ht hz in
theorem compared : Implicit.Compared atTop (clock N) c (s.timeRef ∘ s.target)
    (ZeroGraph.central C ∘ s.stage.rest.atHit) := by
  have h := hx.mono fun _ hi => congrArg Prod.fst hi
  obtain ⟨v,hv⟩ := (s.regular hx hr).limit
  have hu := ht.limit.comp s.stage.rest.hits
  exact ⟨.bounded (time N) (hv.norm.eventually (eventually_le_nhds (lt_add_one _))),
    .bounded (time N) (hu.norm.eventually (eventually_le_nhds (lt_add_one _))),
    (s.Q.heights_close A x ξ t (time N) h s.near (ZeroGraph.central C) (ZeroGraph.anchor C hz)).weaken hc⟩

include hx hr hc hj hg ht hz in
theorem extend_pull {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f j : Y.points → H} {e : ℝ} {k : ℕ} (he : e ≤ c)
    (hh : Implicit.Jets atTop (clock N) e ξ Y.box.atHit k f j) :
    Implicit.Jets atTop (clock N) e s.target s.stage.rest.atHit k
      (f ∘ s.Q.ref p ∘ s.stage.plan s.timeRef) (j ∘ s.Q.forward ∘ ZeroGraph.embed C) := by
  have h := s.regular hx hr
  have h₁ : SolvesAt s.stage atTop s.target (s.ideal F u a) s.timeRef :=
    ⟨h.root,h.eqn,h.core.analytic,h.slope⟩
  have h₂ := solves_at ht hg.differentiated.analytic s.stage.rest.hits
  have hy : s.stage.plan (ZeroGraph.central C) ∘ s.stage.rest.atHit =ᶠ[atTop] s.Q.Z.box.atHit :=
    ZeroGraph.anchor C hz
  have hx' := s.aligned_stage hx
  exact solve_pull (time N) h₁ h₂ (s.compared hx hr (he.trans hc) C ht hz)
    (fun n => jets_points (jets_weaken (hj n) he) hx'.symm hy.symm)
    (jets_points (s.pull (he.trans hc) hh) hx'.symm hy.symm)

end Execution
end Workspace.Setup

end Hilbert16.Insertion

module

public import Hilbert16.Insertion.ExecutionStart
public import Hilbert16.Insertion.ExecutionStep

@[expose] public section

/-! A fixed finite cost for each divisor works on all later
subsequences, before any Taylor depth is chosen. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {V E T : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup T] [NormedSpace ℝ T]

variable {K : GraphRules} {B : Vertex K} {α : Type} {D : System α} {W : Workspace B D}
  {L : HitFloor} {F : W.Inputs → E} {p : X D.f × V → W.Ord} {x : ℕ → X D.f × V}
  {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)

include hσ in
theorem Split.Regular.pull {A : Split V T} {f : X D.f × V → ℝ} {z : ℕ → X D.f × T}
    {t : X D.f × T → ℝ} (hr : A.Regular z f t) : A.Regular (z ∘ σ) f t := by
  obtain ⟨c,hc⟩ := hr.limit
  obtain ⟨r,hr',hd⟩ := hr.slope
  exact ⟨⟨c,hc.comp hσ⟩,hσ.eventually hr.root,hσ.eventually hr.eqn,
    hr.core.refine (tendsto_map.comp hσ),r,hr',hd.comp hσ⟩

namespace Workspace
theorem factor_cost {x : ℕ → W.Inputs} {c} (hx : Tendsto x atTop (W.ranges c))
    {a : Exponent (D.n+1)} (ha : 0 ≤ a) (hv : L.Visible (W.factor a ∘ x)) :
    ∃ q, IntervalPower L q (W.factor a ∘ x) := by
  apply interval_power hv
  rcases ha.eq_or_lt with rfl|ha
  · simp [factor]
  have ht : Tendsto (W.factor a ∘ x) atTop (𝓝 0) := (D.thickScales.small ha _).comp ((W.approach c).comp hx)
  exact (ht.eventually (eventually_le_nhds zero_lt_one)).mono fun i hi => ⟨D.W.pos a _,hi⟩

variable {Y : Vertex K} {M : W.Setup Y} {ξ : ℕ → Y.points} {G : Y.points → E} {U : Y.fields} {a b : ℝ}

theorem Setup.Matches.weaken (h : M.Matches L ξ F G U b) (hb : a ≤ b) :
    M.Matches L ξ F G U a := by
  refine ⟨h.fields,h.near.weaken hb,h.zero,h.row,fun u k => jets_weaken (h.num u k) hb,?_⟩
  intro r hr hv
  obtain ⟨h₁,g,h₂,h₃,h₄⟩ := h.weight r hr hv
  exact ⟨h₁,g,h₂,h₃,fun k => jets_weaken (h₄ k) hb⟩

def Executable (W : Workspace B D) (F : W.Inputs → E) (L : HitFloor)
    (p : X D.f × V → W.Ord) (x : ℕ → X D.f × V) (a b : ℝ) : Prop :=
  ∀ {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) {Y : Vertex K} {M : W.Setup Y}
    {ξ : ℕ → Y.points} {G : Y.points → E} {U : Y.fields},
      M.Matches (L.pull hσ) ξ F G U b → M.project ∘ ξ =ᶠ[atTop] W.trace p ∘ x ∘ σ →
        Nonempty (M.Execution (L.pull hσ) ξ G U p (x ∘ σ) a)
end Workspace

end Hilbert16.Insertion

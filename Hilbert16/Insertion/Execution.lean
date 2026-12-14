module

public import Hilbert16.Insertion.ReplayRows
public import Hilbert16.Insertion.ProgramSigned

@[expose] public section

/-! Input estimates for replaying a system of numerator rows.
The reference points belong to the same enlarged space, but
can differ in the additional free and ordinary coordinates. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {V E : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace Workspace.Setup
variable {K : GraphRules} {B Y : Vertex K} {α : Type} {D : System α} {W : Workspace B D}
  (M : W.Setup Y) (N : HitFloor) (ξ : ℕ → Y.points) (F : W.Inputs → E) (G : Y.points → E) (U : Y.fields)

structure Matches (b : ℝ) : Prop where
  fields : Y.available U
  near : Implicit.Rate atTop (clock N) b (fun i => ξ i - Y.box.atHit i)
  zero : ∀ᶠ i in atTop, G (Y.box.atHit i) = 0
  row : ∀ u : E →L[ℝ] ℝ, u ∘ G ∈ U
  num : ∀ (u : E →L[ℝ] ℝ) k,
    Implicit.Jets atTop (clock N) b ξ Y.box.atHit k (u ∘ F ∘ M.project) (u ∘ G)
  weight : ∀ a : Exponent (D.n+1), 0 ≤ a → N.Visible (W.factor a ∘ M.project ∘ ξ) →
    (∀ k, Dampens atTop (clock N) ξ k (W.factor a ∘ M.project)) ∧
      ∃ g ∈ U, Divisor Y.chart N g ∧
        ∀ k, Implicit.Jets atTop (clock N) b ξ Y.box.atHit k (W.factor a ∘ M.project) g

structure Execution (p : X D.f × V → W.Ord) (x : ℕ → X D.f × V) (b : ℝ) where
  Q : M.Cursor V
  path : Program K Y N U Q.Z (pulled U Q.forward) id Q.forward
  near : Implicit.Rate atTop (clock N) b (fun i => Q.shadow x ξ i - Q.Z.box.atHit i)
  rows : Module.finrank ℝ W.Ord ≤ Module.finrank ℝ V + Module.finrank ℝ (zeroRows (B := Q.Z.box) (G ∘ Q.forward))
  pull : ∀ {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] {f g : Y.points → H} {c k}, c ≤ b →
    Implicit.Jets atTop (clock N) c ξ Y.box.atHit k f g →
      Implicit.Jets atTop (clock N) c (Q.shadow x ξ) Q.Z.box.atHit k (f ∘ Q.ref p) (g ∘ Q.forward)

variable {M N ξ F G U} {p : X D.f × V → W.Ord} {x : ℕ → X D.f × V} {b c : ℝ}

def Execution.weaken (s : M.Execution N ξ G U p x b) (h : c ≤ b) : M.Execution N ξ G U p x c :=
  ⟨s.Q,s.path,s.near.weaken h,s.rows,fun ht => s.pull (ht.trans h)⟩

theorem Execution.zero (s : M.Execution N ξ G U p x b)
    (h : Module.finrank ℝ W.Ord = Module.finrank ℝ V + Module.finrank ℝ E) :
    G ∘ s.Q.forward =ᶠ[s.Q.Z.box.nearby] 0 := by
  have hr := s.rows
  apply rows_vanish; omega

omit [FiniteDimensional ℝ E] in
theorem Execution.dampens (s : M.Execution N ξ G U p x b) (hb : 0 ≤ b)
    {k : ℕ} {f : Y.box.Scalar} (hf : Dampens atTop (clock N) ξ k f) :
    Dampens atTop (clock N) (s.Q.shadow x ξ) k (f ∘ s.Q.ref p) := by
  intro n hn
  obtain ⟨g,he,hg⟩ := hf n hn
  have ht : Implicit.Jets atTop (clock N) 0 ξ Y.box.atHit k g (fun _ => 0) :=
    jets_trans (hg.jets le_rfl) (Implicit.Jets.const (time N) _) (time N)
  exact ⟨_,congrArg (· ∘ s.Q.ref p) he,JetRate.of_jets (s.pull hb ht)⟩

end Workspace.Setup

end Hilbert16.Insertion

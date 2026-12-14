module

public import Hilbert16.Insertion.ExecutionPull

@[expose] public section

/-! Replay one scalar equation. Its pivot adds an independent row
and consumes at most the order of its visible monomial divisor. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {V E T : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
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


variable (w : K.WidthRules) (d : K.Differential) (m : K.Parameters)
  (h : M.Matches N ξ F G U b) (ha : 0 ≤ a) {q : ℕ}
  (hpow : IntervalPower N q (W.factor a ∘ M.project ∘ ξ)) (hq : (q:ℝ) < b)
include s hx hr w d m h ha hpow hq

theorem step : Nonempty (M.Execution N ξ G U (p ∘ A.plan t) x (b-q)) := by
  obtain ⟨g,hg,hD,hj⟩ := s.matched_row hx hr h ha hpow hq
  obtain ⟨C,H,hH,hS,he⟩ := s.find_root hx hr h hg hD w d m (sub_pos.mpr hq) hj
  let Q := s.Q.next A (ZeroGraph.central C) hH
  have hz := s.row_zero (u := u) (g := g) h
  have ht := ZeroGraph.anchor C hz
  have hc : b - q ≤ b := sub_le_self _ (Nat.cast_nonneg q)
  refine ⟨Q,?_,?_,?_,?_⟩
  · have hp := Program.root s.Q.Z N (pulled U s.Q.forward) (s.admissible h hg hD) hS.solves ht hH he hS.pull
    refine (Program.append strictMono_id s.path hp).restrict ?_
    rintro f ⟨y,hy,rfl⟩; exact ⟨y ∘ s.Q.forward,⟨y,hy,rfl⟩,rfl⟩
  · exact (s.Q.shadows_close A x ξ t (time N) (hx.mono fun _ hi => congrArg Prod.fst hi) s.near
       (ZeroGraph.central C) ht).weaken hc
  · have hi : Module.finrank ℝ (zeroRows (B := s.Q.Z.box) (G ∘ s.Q.forward)) <
        Module.finrank ℝ (zeroRows (B := Q.Z.box) (G ∘ Q.forward)) :=
      more_rows (G ∘ s.Q.forward) u (g := g ∘ s.Q.forward) hS.solves (s.path.reads.pull hD N.visible_r).nonzero
    have hj := A.e.toLinearEquiv.finrank_eq
    rw [Module.finrank_prod,Module.finrank_self] at hj
    have hs := s.rows
    omega
  intro Z _ _ f j e k hk hu
  rw [s.Q.ref_next]
  exact s.extend_pull hx hr hc hj C (s.actual_signed h hg hD w d m) hS.solves hz hk hu

end Execution
end Workspace.Setup

end Hilbert16.Insertion

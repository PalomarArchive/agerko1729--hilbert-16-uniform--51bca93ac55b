module

public import Hilbert16.Flags.PhysicalRead

@[expose] public section

/-! Convergent expressions on a probe and full smooth limits of its signed functions. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Elimination Transfer
variable {α Y E I : Type} {B : Box} {D : System α} {G : StateGraph D B}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
  {ξ : B.Y → Y} {bg : Fin (D.n+1) → Y → ℂ} {τ : B.X × B.Y → B.Y}

section
variable [CompleteSpace Y]
  (h : G.Probe ξ bg τ) (a : G.PreparedMap ξ bg τ Prod.snd B.b)
include h a

theorem PreparedMap.args [Fintype I] {s : I → Exponent (D.n+1)} (hs : ∀ i, 0 < s i) :
    G.PreparedMap ξ bg τ (G.W.args s) (B.b,0) :=
  a.prod h (PreparedMap.pi h (fun i => prepared_power (hs i)))

theorem PreparedMap.read {F : B.Scalar} (hf : G.W.AnalyticRead F) : ∃ c, G.Prepared ξ bg τ F c := by
  obtain ⟨I,hI,s,t,hs,ht,he⟩ := hf
  exact ⟨_,((a.args h hs).apply h ht).congr he⟩

theorem PreparedMap.regular {F : B.Scalar} (hf : G.W.Regular F) : F ∈ G.physical ξ bg τ := by
  obtain ⟨P,I,hP,hI,A,t,ht,he⟩ := hf
  refine physical_congr ?_ he
  rw [Scales.generated_eq_sum]
  exact (G.physical ξ bg τ).sum_mem (fun i _ => (G.physical ξ bg τ).mul_mem
    (G.physical_power ξ bg τ _) ((a.args h A.pos).apply h (ht i)).mem)

end

variable (G ξ bg τ)
structure Calculus : Prop where
  probe : G.Probe ξ bg τ
  velocity : G.Velocity ξ bg τ
  ordinary : G.PreparedMap ξ bg τ Prod.snd B.b

variable {G ξ bg τ} [FiniteDimensional ℂ Y] (h : G.Calculus ξ bg τ) {F : B.Scalar}
include h

theorem Calculus.differentiated (hf : F ∈ G.physical ξ bg τ) : G.W.Differentiated F := by
  have : CompleteSpace Y := FiniteDimensional.complete ℂ Y
  exact h.velocity.differentiated h.probe hf (fun _ hu => (h.ordinary.apply h.probe hu).mem)

theorem Calculus.normalized (hf : F ∈ G.physical ξ bg τ) :
    B.Identical F ∨ ∃ H : G.W.First F, G.W.normalize H.order F ∈ G.physical ξ bg τ ∧
      B.Limits (G.W.normalize H.order F) H.coeff := by
  have : CompleteSpace Y := FiniteDimensional.complete ℂ Y
  rcases h.probe.physical_order hf with he | ⟨⟨H⟩⟩
  · exact Or.inl (Box.identical_of_nearby he)
  have hr := physical_normalize hf H.order
  exact Or.inr ⟨H,hr,(h.differentiated hr).limits H.analytic H.limit⟩

end Hilbert16.Insertion.StateGraph


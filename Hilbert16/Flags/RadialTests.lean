module

public import Hilbert16.Flags.RadialUniqueness
public import Hilbert16.Flags.Intrinsic.Seam

@[expose] public section

/-! All directional tests together force a common leading
coefficient on the complexified ordinary parameter space. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α : Type} {B : Box} {D : System α} (G : StateGraph D B)
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {f : B.Scalar}
  {D' : Tree D.n Y (D.n+1)} {g : Bool → Y → ℂ} {v : Exponent (D.n+1)} {d : ℕ}
  {O : Set (ComplexSpace B.Y)} {ρ : ComplexSpace B.Y → Y}

structure Survey {β : Type} (m : Filter β) (J : Set Y) (U : Tree D.n Y (D.n+1)) where
  l : Filter α
  ne : l.NeBot
  L : Layout D.f l D.n
  A : ℝ
  B : ℝ
  U' : ℝ
  p : ℝ
  drift : Option ℝ
  family : L.Moving m A B U' p drift
  W : Fin (D.n+1) → β × ℂ → ℂ
  X : ℕ → β × ℂ → Point D.n Y
  valid : family.Traversal W X J U

structure RadialTests (ρ : ComplexSpace B.Y → Y) (O : Set (ComplexSpace B.Y))
    (U : Tree D.n Y (D.n+1)) : Prop where
  near : O ∈ 𝓝 (incline B.Y B.b)
  connected : IsPreconnected O
  analytic : AnalyticOnNhd ℂ ρ O
  probes : ∀ w : B.Y,∃ (β : Type) (m : Filter β) (_ : m.NeBot)
    (S : Survey (D:=D) m (ρ '' O) U),∀ᶠ x in S.family.points 0 (S.family.zone 0),
      (S.X 0 x).2 = ρ (radial B.b w (S.family.Z 0 x)⁻¹)

variable (h : RadialTests ρ O D')
include h

lemma RadialTests.legal : D'.Legal (ρ '' O) := by
  obtain ⟨_,_,_,S,_⟩ := h.probes 0
  exact S.valid.legal

theorem RadialTests.agreement (hv : Tree.Lead (ρ '' O) D' v g d)
    (hg : ∀ σ,AnalyticOnNhd ℂ (g σ) (ρ '' O)) : EqOn (g false) (g true) (ρ '' O) := by
  have ha (σ) : AnalyticOnNhd ℂ (g σ ∘ ρ) O := fun y hy =>
    (hg σ _ (mem_image_of_mem ρ hy)).comp (h.analytic y hy)
  have hx := mem_of_mem_nhds h.near
  have hr : g false ∘ ρ =ᶠ[𝓝 (incline B.Y B.b)] g true ∘ ρ := by
    refine radial_unique (ha _ _ hx) (ha _ _ hx) fun w => ?_
    obtain ⟨β,m,hm,S,hs⟩ := h.probes w
    have := S.ne
    exact S.valid.line_agreement (v:=fun σ => (g σ ∘ ρ) ∘ radial B.b w) hv
      (fun σ => (ha σ _ hx).comp_of_eq (radial_analytic _ _ _) (radial_zero _ _))
      (fun σ => hs.mono fun x he => congrArg (g σ) he)
  rintro _ ⟨x,hx',rfl⟩
  exact (ha false).eqOn_of_preconnected_of_eventuallyEq (ha true) h.connected hx hr hx'

end Hilbert16.Insertion.StateGraph


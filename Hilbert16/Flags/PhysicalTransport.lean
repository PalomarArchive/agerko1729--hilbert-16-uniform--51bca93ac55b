module

public import Hilbert16.Flags.PhysicalProfile

@[expose] public section

/-! Transfer of an entire signed algebra when the old ordinary state
has a bounded representative on the new chart. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Elimination Transfer
variable {α X Y : Type} {B C : Box} {D : System α} (G : StateGraph D B) (H : StateGraph D C)
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X]
  (ξ : B.Y → Y) (bg : Fin (D.n+1) → Y → ℂ) (τ : B.X × B.Y → B.Y)
  (η : C.Y → X) (bh : Fin (D.n+1) → X → ℂ) (σ : C.X × C.Y → C.Y)
  (q : C.X × C.Y → B.X × B.Y)

structure Transport : Prop where
  goes : Tendsto q C.nearby B.nearby
  scales : ∀ e, G.W.monomial e ∘ q =ᶠ[C.nearby] H.W.monomial e
  input : ∀ {F g}, D.M.StrongValue bg (ξ B.b) F g →
    ∃ V v, D.M.StrongValue bh (η C.b) V v ∧
      V ∘ H.pointAt η σ =ᶠ[C.nearby] F ∘ G.pointAt ξ τ ∘ q ∧ v (η C.b) = g (ξ B.b)

variable {G H ξ bg τ η bh σ q} (h : G.Transport H ξ bg τ η bh σ q)
include h

theorem Transport.pull {f : B.X × B.Y → ℂ} (hf : G.Physical ξ bg τ f) : H.Physical η bh σ (f ∘ q) := by
  induction hf with
  | input hf =>
    obtain ⟨V,v,hv,he,_⟩ := h.input hf
    exact (Physical.input hv).congr he
  | power e => exact (Physical.power e).congr ((h.scales e).symm.fun_comp Complex.ofReal)
  | add _ _ ih ik => exact ih.add ik
  | mul _ _ ih ik => exact ih.mul ik
  | congr _ he ih => exact ih.congr (he.comp_tendsto h.goes)

theorem Transport.prepared {f : B.Scalar} {c : ℝ} (hf : G.Prepared ξ bg τ f c) :
    H.Prepared η bh σ (f ∘ q) c := by
  obtain ⟨F,g,hf,he,hc⟩ := hf
  obtain ⟨V,v,hv,he',hc'⟩ := h.input hf
  exact ⟨V,v,hv,he'.trans (he.comp_tendsto h.goes),hc'.trans hc⟩

variable [IsScalarTower ℝ ℂ Y] [IsScalarTower ℝ ℂ X]

theorem Transport.physical {f : B.Scalar} (hf : f ∈ G.physical ξ bg τ) :
    f ∘ q ∈ H.physical η bh σ := h.pull hf

omit h
variable [CompleteSpace Y] [CompleteSpace X]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [FiniteDimensional ℂ E] {k : X → Y} {r : X × E → Y} {U : Point D.n X → E} {u : X → E}

theorem transport_of_rebase (hq : Tendsto q C.nearby B.nearby) (hk : AnalyticAt ℂ k (η C.b))
    (hk' : k (η C.b) = ξ B.b) (hu : D.M.StrongMap (fun i => bg i ∘ k) (η C.b) U u)
    (hr : AnalyticAt ℂ r (η C.b,u (η C.b))) (hr' : r (η C.b,u (η C.b)) = ξ B.b)
    (he : ∀ᶠ w in C.nearby,
      G.pointAt ξ τ (q w) = Prod.map id r (insertArg U (H.pointAt η σ w))) :
    G.Transport H ξ bg τ η (fun i => bg i ∘ k) σ q := by
  refine ⟨hq,?_,?_⟩
  · intro e
    filter_upwards [he] with w hw
    apply Complex.ofReal_injective
    rw [comp_apply,← G.point_character ξ τ,← H.point_character η σ,hw]
    rfl
  intro F g hf
  have hK : AnalyticAt ℂ (k ∘ Prod.fst) (η C.b,u (η C.b)) := hk.comp_of_eq analyticAt_fst rfl
  have ha := hf.rebase hK hr hk' hr'
  have hv := hu.assign rfl ha
  exact ⟨_,_,hv,he.mono fun _ hw => (congrArg F hw).symm,congrArg g hr'⟩

end Hilbert16.Insertion.StateGraph


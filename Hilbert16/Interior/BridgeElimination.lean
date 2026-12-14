module

public import Hilbert16.Interior.BridgeRelease
public import Hilbert16.Elimination.Application

@[expose] public section

/-!
# The analytic obligation after release of all auxiliary coordinates

It is enough to treat polynomial expressions on a saturated
flag in independent jets at linear arguments. Compact
analytic channels and real exponentials may be present.
-/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Bridge
open Elimination
variable {P X Y V W Z : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {T : Set Atom} {D : Datum P X Y} {G : Datum V W Z}

theorem Code.tested (h : Code T D.dom.U D.basic) (hd : D.Derived G) (z : ℕ → V × W)
    (hz : ∀ i, z i ∈ G.dom.U ∧ G.f (z i) = 0) : Nonempty (Tested T G.f z) := by
  obtain ⟨L⟩ := h.lift
  obtain ⟨q,_,_,hG⟩ := D.presentation_basic.derived hd
  exact L.tested D.dom.isOpen G.dom.isOpen hG.maps hG.eqn z hz

def Atom.Ready (a : Atom) : Prop :=
  ∀ (n : ℕ) (q : (Fin n → ℝ) →L[ℝ] a.A.X) (f : (Fin n → ℝ) → ℝ), JetPoly a.f q f →
    ∀ z : ℕ → Fin n → ℝ, (∀ i, q (z i) ∈ a.box ∧ f (z i) = 0) →
      Tendsto (fun i => ‖q (z i)‖) atTop atTop →
      ∀ H : Flagged z, ∃ (σ : ℕ → ℕ) (hs : StrictMono σ) (g : H.box.Scalar),
        Treatable (H.box.sub σ hs) g ∧ (H.box.sub σ hs).SameZeros (f ∘ H.back) g

def Tests (T : Set Atom) := ∀ a, Allowed T a → a.Ready

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] in
theorem Tested.eliminate {f : X → Y} {z : ℕ → X} (A : Tested T f z) (h : Tests T) :
    A.test.AdmitsElimination := by
  intro ht
  let L := A.test
  let n := Module.finrank ℝ A.V.X
  let e : (Fin n → ℝ) ≃L[ℝ] A.V.X := ContinuousLinearEquiv.ofFinrankEq (by simp [n])
  let q := L.args.comp e.toContinuousLinearMap
  let g := Domain.quad ∘ L.eqn ∘ e
  let x := e.symm ∘ L.points
  have hf : JetPoly A.a.f q g := A.equations.quad.pull e.toContinuousLinearMap
  have hx (i) : q (x i) ∈ A.a.box ∧ g (x i) = 0 := by
    change L.args (e (e.symm _)) ∈ _ ∧ Domain.quad (L.eqn (e (e.symm _))) = 0
    rw [e.apply_symm_apply,L.solves]
    exact ⟨A.inside i,by simp [Domain.quad]⟩
  have he : Tendsto (fun i => ‖q (x i)‖) atTop atTop := by
    change Tendsto (fun i => ‖L.args (e (e.symm (L.points i)))‖) atTop atTop
    simpa using ht
  exact ⟨n,e,h _ A.permit n q g hf x hx he⟩

theorem Code.eliminable (h : Code T D.dom.U D.basic) (ht : Tests T) : Continuation.Eliminable D := by
  intro P Q R _ _ _ _ _ _ _ _ _ G hd z _ hz
  obtain ⟨A⟩ := h.tested hd z hz
  exact ⟨A.V.X,A.W.X,A.a.A.X,A.a.B.X,A.W.X,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,A.test,A.eliminate ht⟩

theorem Code.hereditary (h : Code T D.dom.U D.basic) (ht : Tests T) : D.HF :=
  Continuation.Eliminable.hereditary (h.eliminable ht)

end Hilbert16.Interior.Bridge

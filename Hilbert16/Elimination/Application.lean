module

public import Hilbert16.Elimination.Convergent
public import Hilbert16.Elimination.Modes
public import Hilbert16.Continuation.Reduction

@[expose] public section

/-!
# Application to escaping arguments (§14.32)

After saturation the scalar may be normalized or weighted.
Only its zero set near the anchors must agree with the
enlarged equations. All original coordinates are recoverable.
-/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination

/-- A convergent expression on an exponential chart admits
the direct graph argument. A more general expression needs
the calculus of the exact mode. -/
def Treatable (D : Box) (G : D.Scalar) : Prop :=
  (∃ n, ∃ W : Scales D n, 0 < n ∧ W.Exponential ∧ W.Regular G) ∨
  (∃ K : Calculus, K.eligible D G)

theorem Treatable.exact {D : Box} {G : D.Scalar} (h : Treatable D G) : ¬ D.Isolated G := by
  rcases h with ⟨_,W,hn,he,hr⟩ | ⟨K,h⟩
  · exact Scales.exact_regular he hn hr
  exact K.exact D G h

theorem Language.Constructions.treatable {P : Language} (K : P.Constructions)
    {B : Chart} {F : B.Scalar} (h : P.eligible B F) : Treatable B.box F :=
  Or.inr ⟨K.calculus,_,B.W,h⟩

theorem Flagged.treatable {ι : Type} [Fintype ι] {a : ℕ → ι → ℝ} (C : Flagged a)
    {G : C.box.Scalar} (h : C.weights.Regular G) : Treatable C.box G :=
  Or.inl ⟨_,C.weights,Nat.zero_lt_succ _,C.exponential,h⟩

end Hilbert16.Elimination

namespace Hilbert16.Continuation
open Elimination

variable {X E : Type} [TopologicalSpace X] [Zero E] {f : X → E} {z : ℕ → X}
variable {V W A B C : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]

namespace Enlargement
variable (L : Enlargement f z V W A B C)

def AdmitsElimination : Prop :=
  Tendsto (fun i => ‖L.args (L.points i)‖) atTop atTop →
    ∃ (n : ℕ) (e : (Fin n → ℝ) ≃L[ℝ] V),
      ∀ H : Flagged (e.symm ∘ L.points), ∃ (σ : ℕ → ℕ) (hs : StrictMono σ)
        (G : H.box.Scalar), Treatable (H.box.sub σ hs) G ∧
        (H.box.sub σ hs).SameZeros (Domain.quad ∘ L.eqn ∘ e ∘ H.back) G

theorem impossible_of_elimination (h : L.AdmitsElimination) (hi : Injective z)
    (hz : ∀ i, z i ∈ isolatedZeros f) : False := by
  have he := L.escape hi hz
  obtain ⟨n,e,h⟩ := h he
  let a := e.symm ∘ L.points
  have he' : Tendsto (fun i => ‖(L.args ∘ e) (a i)‖) atTop atTop := by
    simpa only [a,comp_apply,ContinuousLinearEquiv.apply_symm_apply] using he
  obtain ⟨H⟩ := flagged_of_escape (L.args.continuous.comp e.continuous) he'
  obtain ⟨σ,hs,G,hK,hG⟩ := h H
  let g := Domain.quad ∘ L.eqn ∘ e ∘ H.back
  have hh : ∀ᶠ i in atTop, ∀ᶠ v in 𝓝 (H.box.atHit i), g v = 0 ↔ L.eqn (e (H.back v)) = 0 :=
    Eventually.of_forall fun _ => Eventually.of_forall fun _ => by simp [g,Domain.quad]
  have hp : ∀ᶠ i in atTop, (e ∘ a) i ∈ isolatedZeros L.eqn :=
    Eventually.of_forall fun i => by simpa [a] using L.isolated hz i
  have hg := (H.lift e L.eqn g hh).isolated hp
  exact hK.exact ((hg.sub hs).transfer hG)

end Enlargement

def HasElimination (f : X → E) (z : ℕ → X) : Prop :=
  ∃ (V W A B C : Type)
    (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : FiniteDimensional ℝ V)
    (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W) (_ : FiniteDimensional ℝ W)
    (_ : NormedAddCommGroup A) (_ : NormedSpace ℝ A) (_ : FiniteDimensional ℝ A)
    (_ : NormedAddCommGroup B) (_ : NormedSpace ℝ B) (_ : FiniteDimensional ℝ B)
    (_ : NormedAddCommGroup C) (_ : NormedSpace ℝ C) (_ : FiniteDimensional ℝ C)
    (L : Enlargement f z V W A B C), L.AdmitsElimination

/-- Required on sequences of solutions in the total space of
each derived system. No isolation hypothesis enters these data. -/
def Eliminable (D : Datum A B C) : Prop :=
  ∀ {P Q R : Type}
      [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
      [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
      [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]
    (G : Datum P Q R), D.Derived G → ∀ z : ℕ → P × Q, Injective z →
      (∀ i, z i ∈ G.dom.U ∧ G.f (z i) = 0) → HasElimination G.f z

theorem Eliminable.hereditary {D : Datum A B C} (h : Eliminable D) : D.HF := by
  intro P Q R _ _ _ _ _ _ _ _ _ G hd
  by_contra hn
  rw [G.isolated_eq] at hn
  let e := Set.Infinite.natEmbedding _ hn
  let z := fun i => (e i).val
  have hi : Injective z := Subtype.val_injective.comp e.injective
  have hz : ∀ i, z i ∈ G.dom.U ∩ isolatedZeros G.f := fun i => (e i).property
  obtain ⟨V,W,A,B,C,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,L,hL⟩ :=
    h G hd z hi (fun i => ⟨(hz i).1,(hz i).2.1⟩)
  exact L.impossible_of_elimination hL hi (fun i => (hz i).2)

end Hilbert16.Continuation

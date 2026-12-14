module

public import Hilbert16.Insertion.ProgramLift

@[expose] public section

/-! Appending a finite-dimensional block of bounded parameters
by successive one-dimensional insertions. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B} {K : GraphRules}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {a : ℕ → V} {hg : K.good G}

structure AddParams (G : StateGraph D B) (hg : K.good G) (a : ℕ → V) where
  box : Box
  H : StateGraph D box
  good : K.good H
  free : box.X ≃L[ℝ] B.X
  split : box.Y ≃L[ℝ] B.Y × V
  old : box.X × box.Y →L[ℝ] B.X × B.Y
  exact_old : ∀ z, old z = (free z.1,(split z.2).1)
  agree : ∀ z, H.push z = G.push (old z)
  hit : ∀ i, old (box.atHit i) = B.atHit i
  extra : ∀ i, (split (box.y i)).2 = a i
  program : ∀ L U, Program K (Vertex.of hg) L U (Vertex.of good) (pulled U old) id old

namespace AddParams
variable (P : AddParams G hg a)

omit [FiniteDimensional ℝ V] in
theorem goes : Tendsto P.old P.box.ranges B.ranges := by
  let L : HitFloor := ⟨fun i => 1/((i:ℝ)+1),Eventually.of_forall (fun _ => by positivity),
    tendsto_one_div_add_atTop_nhds_zero_nat⟩
  exact (P.program L ∅).reads.goes

def empty [Subsingleton V] (hg : K.good G) (a : ℕ → V) : AddParams G hg a := by
  letI : Unique V := ⟨⟨0⟩,fun _ => Subsingleton.elim _ _⟩
  refine ⟨B,G,hg,ContinuousLinearEquiv.refl ℝ _,(ContinuousLinearEquiv.prodUnique ℝ _ _).symm,
    ContinuousLinearMap.id ℝ _,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => Subsingleton.elim _ _,?_⟩
  intro L U
  exact Program.evaluate (Vertex.of hg) L U _ (by rintro _ ⟨_,h,rfl⟩; exact .input h)

def change {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (e : V ≃L[ℝ] E) {b : ℕ → E} (h : ∀ i, e (a i) = b i) : AddParams G hg b where
  box := P.box
  H := P.H
  good := P.good
  free := P.free
  split := P.split.trans ((ContinuousLinearEquiv.refl ℝ _).prodCongr e)
  old := P.old
  exact_old := P.exact_old
  agree := P.agree
  hit := P.hit
  extra i := (congrArg e (P.extra i)).trans (h i)
  program := P.program

end AddParams
end Hilbert16.Insertion

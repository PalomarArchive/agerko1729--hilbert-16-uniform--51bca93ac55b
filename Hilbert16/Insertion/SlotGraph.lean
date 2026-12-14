module

public import Hilbert16.Insertion.Slots

@[expose] public section

/-! A graph over an extended layout is the original graph with
extra independent coordinates. This is an identity on the whole space. -/

noncomputable section
open Function Filter Set Topology
open scoped Classical
namespace Hilbert16.Insertion.Slots
open Elimination Flags
variable {α β γ : Type} {D : System α} {E : System β} {F : System γ}
  {B C A : Box} {I : D.Copy} {J : E.Copy} {N : F.Copy}
  (S : Slots D E) (G : StateGraph I.sys B) (H : StateGraph J.sys C)

def project (e : C.Y ≃L[ℝ] B.Y × S.V) : C.X × C.Y →L[ℝ] B.X × B.Y :=
  ((G.free.symm.toContinuousLinearMap.comp S.first).comp H.free.toContinuousLinearMap).prodMap
    ((ContinuousLinearMap.fst _ _ _).comp e.toContinuousLinearMap)

structure Graph where
  split : C.Y ≃L[ℝ] B.Y × S.V
  states : ∀ p, S.split (H.state p) = (G.state (S.project G H split p),(split p.2).2)
  goes : Tendsto (S.project G H split) C.ranges B.ranges

namespace Graph
variable {S G H} (P : S.Graph G H)
abbrev old := S.project G H P.split

theorem square (q) : S.old (H.push q) = G.push (P.old q) :=
  Prod.ext (G.free.apply_symm_apply _).symm (congrArg Prod.fst (P.states q))

theorem mono (a : Exponent (D.n+1)) :
    ∃ b : Exponent (E.n+1), G.W.monomial a ∘ P.old = H.W.monomial b := by
  obtain ⟨b,hb⟩ := S.mono a
  refine ⟨b,?_⟩
  rw [G.mono,H.mono,I.mono,J.mono,← hb]
  exact funext fun q => congrArg _ (P.square q).symm

abbrev vacuous (G : StateGraph I.sys B) : (empty D).Graph G G where
  split := (ContinuousLinearEquiv.prodUnique ℝ B.Y (Fin 0 → ℝ)).symm
  states q := by
    have ht : (G.free.symm (G.free q.1),q.2) = q := Prod.ext (G.free.symm_apply_apply _) rfl
    exact Prod.ext (congrArg G.state ht.symm) rfl
  goes := tendsto_id.congr' (Eventually.of_forall fun q => Prod.ext (G.free.symm_apply_apply _).symm rfl)

theorem vacuous_old (q) : (vacuous G).old q = q := Prod.ext (G.free.symm_apply_apply _) rfl

variable {T : Slots E F} {U : StateGraph N.sys A} (Q : T.Graph H U)

abbrev both : A.Y ≃L[ℝ] B.Y × (S.append T).V :=
  Q.split.trans ((P.split.prodCongr (ContinuousLinearEquiv.refl ℝ T.V)).trans
    (ContinuousLinearEquiv.prodAssoc ℝ _ _ _))

theorem project_both (z) : (S.append T).project G U (P.both Q) z = P.old (Q.old z) :=
  Prod.ext (congrArg (G.free.symm ∘ S.first) (H.free.apply_symm_apply _).symm) rfl

def append : (S.append T).Graph G U where
  split := P.both Q
  states q := by
    rw [P.project_both Q]
    have h := Q.states q
    change ((S.split (T.split (U.state q)).1).1,(S.split (T.split (U.state q)).1).2,(T.split (U.state q)).2) = _
    rw [h,P.states]
    rfl
  goes := (P.goes.comp Q.goes).congr' (Eventually.of_forall fun q => (P.project_both Q q).symm)

theorem append_old (z) : (P.append Q).old z = P.old (Q.old z) := P.project_both Q z

end Graph
end Hilbert16.Insertion.Slots

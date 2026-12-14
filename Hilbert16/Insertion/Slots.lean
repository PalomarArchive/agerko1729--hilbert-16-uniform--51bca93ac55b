module

public import Hilbert16.Insertion.Copy

@[expose] public section

/-! Projections through finitely many independent width insertions. -/

noncomputable section
open Function Filter Set Topology
open scoped Classical
namespace Hilbert16.Insertion
open Elimination Flags
variable {α β γ : Type} {D : System α} {E : System β} {F : System γ}

structure Slots (D : System α) (E : System β) where
  V : Type
  [grp : NormedAddCommGroup V]
  [space : NormedSpace ℝ V]
  [dim : FiniteDimensional ℝ V]
  first : X E.f →L[ℝ] X D.f
  split : Y E.f ≃L[ℝ] Y D.f × V
  drifts : Tendsto first E.box.drift D.box.drift
  nodes : ∀ i, ∃ j, ∀ p : Space E.f, D.node i (first p.1,(split p.2).1) = E.node j p

attribute [instance] Slots.grp Slots.space Slots.dim

namespace Slots
variable (S : Slots D E) (T : Slots E F)

def old : Space E.f →L[ℝ] Space D.f :=
  S.first.prodMap ((ContinuousLinearMap.fst _ _ _).comp S.split.toContinuousLinearMap)

def empty (D : System α) : Slots D D where
  V := Fin 0 → ℝ
  first := ContinuousLinearMap.id ℝ _
  split := (ContinuousLinearEquiv.prodUnique ℝ _ _).symm
  drifts := tendsto_id
  nodes i := ⟨i,fun _ => rfl⟩

def append : Slots D F where
  V := S.V × T.V
  first := S.first.comp T.first
  split := T.split.trans ((S.split.prodCongr (ContinuousLinearEquiv.refl ℝ T.V)).trans
    (ContinuousLinearEquiv.prodAssoc ℝ _ _ _))
  drifts := S.drifts.comp T.drifts
  nodes i := by
    obtain ⟨j,hj⟩ := S.nodes i
    obtain ⟨k,hk⟩ := T.nodes j
    exact ⟨k,fun p => (hj (T.old p)).trans (hk p)⟩

theorem append_old (p) : (S.append T).old p = S.old (T.old p) := rfl

theorem vicinity {p : ℕ → Space E.f} (t : E.Vicinity p atTop) :
    Nonempty (D.Vicinity (S.old ∘ p) atTop) := by
  have ht := S.drifts.comp (E.box.translates t.far t.drift)
  have hu := (continuous_fst.tendsto _).comp ((S.split.continuous.tendsto _).comp t.snd)
  exact D.in_vicinity (ht.prodMk hu)

theorem mono (a : Exponent (D.n+1)) :
    ∃ b : Exponent (E.n+1), D.W.monomial a ∘ S.old = E.W.monomial b := by
  choose j hj using S.nodes
  let b := toLex (fun k : Fin (E.n+1) => ∑ i : Fin (D.n+1), if k = (j i.rev).rev then ofLex a i else 0)
  refine ⟨b,funext fun z => ?_⟩
  apply congrArg (fun x : ℝ => Real.exp (-x))
  simp only [Scales.charge,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,b,ofLex_toLex,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  change _ * D.node i.rev (S.old z) = _ * E.node (j i.rev).rev.rev z
  rw [Fin.rev_rev]
  exact congrArg (ofLex a i * ·) (hj _ z)

end Slots
end Hilbert16.Insertion

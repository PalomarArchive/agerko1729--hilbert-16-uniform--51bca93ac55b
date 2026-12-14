module

public import Hilbert16.Insertion.JetTools

@[expose] public section

/-! All derivative orders can be requested after fixing the defining equations. -/

noncomputable section
open Function Set Filter Topology Asymptotics
open scoped Classical
namespace Hilbert16.Insertion.System
open Flags Elimination Reexpansion
variable {α : Type} {D : System α} {ι : Type*} {l : Filter ι} {L : Floor l} {p q : ι → Space D.f} {k : ℕ}

structure Comparison (D : System α) (L : Floor l) (p q : ι → Space D.f) : Prop where
  ordered : D.Ordered p l
  error : L.Negligible (fun i => p i - q i)
  bound : L.Moderate (Prod.snd ∘ p)

namespace Comparison
variable (T : D.Comparison L p q)
include T

theorem linear {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Space D.f →L[ℝ] E) (hm : L.Moderate (A ∘ p)) : Paired L p q k A :=
  Paired.projection A ⟨hm,(T.error.linear A).congr (Eventually.of_forall fun _ => map_sub _ _ _)⟩

theorem ordinary : Paired L p q k Prod.snd := T.linear (ContinuousLinearMap.snd ℝ _ _) T.bound

theorem affine (A : Y D.f →L[ℝ] ℝ) (c : ℝ) : Paired L p q k (fun z => A z.2 + c) :=
  (T.ordinary.linear A).add (Jets.const c)

theorem node (j) (hm : L.Moderate (D.node j ∘ p)) : Paired L p q k (D.node j) := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    by_cases hj : D.M.dep j
    · have ha : Paired L p q k (fun z => D.bg j z.2) := T.affine _ _
      have ht (i) (hi : D.M.coeff j i ≠ 0) : Paired L p q k (D.node i) := by
        have hh := (D.M.coeff_le_child hi).trans_lt (D.M.child_lt hj)
        exact ih i hh (hm.of_bigO (T.ordered.less hh).isBigO)
      let f := fun z : Space D.f => (∑ i, D.M.coeff j i * D.node i z) + D.bg j z.2
      have he : D.node j = Real.exp ∘ f := funext (D.dependent hj)
      rw [he] at hm ⊢
      exact Paired.exp ((Paired.combination _ ht).add ha) hm
    rw [D.free_node hj] at hm ⊢
    exact T.linear _ hm

theorem charge {a : Exponent (D.n+1)} (hm : L.Moderate (D.W.charge a ∘ p)) :
    Paired L p q k (D.W.charge a) := by
  have he : D.W.charge a = fun z => ∑ j, ofLex a j * D.W.Z j z := by
    funext z
    simp only [Scales.charge,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [he]
  exact Paired.combination _ fun j hj => T.node j.rev (hm.of_bigO (T.ordered.support hj))

theorem form {f : Space D.f → ℝ} (hf : f ∈ D.W.forms) (hm : L.Moderate (f ∘ p)) : Paired L p q k f := by
  obtain ⟨a,A,c,he⟩ := hf
  have ht := T.affine (k := k) A c
  have hv : L.Moderate (D.W.charge a ∘ p) := by
    refine (hm.neg.add ht.value.bound).congr (Eventually.of_forall fun i => ?_)
    change -f (p i) + (A (p i).2 + c) = _
    rw [he]
    dsimp only [comp_apply]
    ring
  rw [funext he]
  exact (T.charge hv).neg.add ht

theorem monomial {a : Exponent (D.n+1)} (hm : L.Moderate (D.W.monomial a ∘ p))
    (hv : L.Visible (D.W.monomial a ∘ p)) : Paired L p q k (D.W.monomial a) :=
  Paired.exp (T.charge (D.W.charge_bound hm hv)).neg hm

end Comparison
end Hilbert16.Insertion.System

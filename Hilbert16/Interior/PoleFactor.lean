module

public import Hilbert16.Interior.BaseBranch
public import Hilbert16.Interior.BaseReal

@[expose] public section

/-!
# Pole lists of a fixed maximum length

The degree may drop. Roots are counted with multiplicity.
The unused coordinates of the list are padded by zero.
-/

noncomputable section
open Set
namespace Hilbert16.Interior.Poles
open Scalar

variable {m : ℕ}

private theorem roots_list (f : Polynomial ℂ) (n : ℕ) (hn : f.natDegree = n) :
    ∃ u : Fin n → ℂ, ∀ y, f.eval y = f.leadingCoeff * ∏ i, (y-u i) := by
  have h := IsAlgClosed.splits f
  let l := f.roots.toList
  have he : n = l.length := by simp [← hn,l,h.natDegree_eq_card_roots]
  rw [he]
  refine ⟨l.get,fun y => ?_⟩
  rw [h.eval_eq_prod_roots,← Multiset.coe_toList f.roots]
  change _ * (l.map (fun z => y-z)).prod = _
  have hi : l.map (fun z => y-z) = List.ofFn (fun i => y-l.get i) := by
    conv_lhs => rw [← List.ofFn_get l,List.map_ofFn]
    rfl
  rw [hi,List.prod_ofFn]

theorem coeff (a : Coeff m) (i : Fin (m+1)) : (algebraic a).coeff i.val = a i := by
  simp [algebraic,Polynomial.finsetSum_coeff,Fin.val_inj]

def index (k : Fin (m+1)) (i : Fin k.val) := Fin.castLT i (i.isLt.trans k.isLt)

structure ListAt (a b : Coeff m) (k : Fin (m+1)) : Prop where
  nonzero : a k ≠ 0
  factor : ∀ y, poly a y = a k * ∏ i : Fin k.val, (y-b (index k i))
  pad : ∀ i, k ≤ i → b i = 0

theorem factorization {a : Coeff m} (ha : a ≠ 0) : ∃ b k, ListAt a b k := by
  have hh : algebraic a ≠ 0 := by
    intro h
    exact ha (funext fun i => by simp [← coeff a i,h])
  let k : Fin (m+1) := ⟨(algebraic a).natDegree,Nat.lt_succ_of_le (algebraic_degree a)⟩
  obtain ⟨u,hu⟩ := roots_list (algebraic a) _ (show _ = k.val from rfl)
  let b : Coeff m := fun i => if h : i.val < k.val then u ⟨i.val,h⟩ else 0
  have hc : (algebraic a).leadingCoeff = a k := coeff a k
  have he (i) : b (index k i) = u i := by unfold b; rw [dite_eq_left (show (index k i).val < k.val from i.isLt)]; rfl
  refine ⟨b,k,?_,?_,?_⟩
  · rw [← hc]; exact Polynomial.leadingCoeff_ne_zero.mpr hh
  · intro y; simpa only [algebraic_eval,hc,he] using hu y
  intro i hi
  exact dite_eq_right (show ¬ i.val < k.val from not_lt.mpr hi)

theorem ListAt.root {a b : Coeff m} {k : Fin (m+1)} (h : ListAt a b k)
    {i : Fin (m+1)} (hi : i < k) : poly a (b i) = 0 := by
  rw [h.factor]
  let j : Fin k.val := ⟨i.val,hi⟩
  have he : ∏ t : Fin k.val, (b i-b (index k t)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _)
  rw [he,mul_zero]

open Filter Base

theorem roots {α X : Type} {F : Setting α X} {a b : X → Coeff m}
    (ha : ∀ i, (fun x => a x i) ∈ ring F) (h : ∀ᶠ x in F.filter, ∃ k, ListAt (a x) (b x) k)
    (i : Fin (m+1)) : (fun x => b x i) ∈ ring F := by
  obtain ⟨k,hk⟩ := Ultrafilter.eventually_exists_iff.mp h
  by_cases hi : i < k
  · refine roots_mem ha (hk.mono fun _ h he => h.nonzero (congrFun he k)) (hk.mono fun _ h => h.root hi)
  exact congr_mem (ring F).zero_mem (hk.mono fun _ h => (h.pad i (le_of_not_gt hi)).symm)

end Hilbert16.Interior.Poles

module

public import Hilbert16.Transfer.Clusters.Axis
public import Hilbert16.Transfer.Layer.Sums
public import Mathlib.Data.List.OfFn

@[expose] public section

/-! Absolutely summable word weights for an arbitrary alphabet. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type*}

lemma word_nonneg {f : I → ℝ} (h : ∀ i, 0 ≤ f i) (w : List I) : 0 ≤ (w.map f).prod := by
  induction w with
  | nil => simp
  | cons i w ih => exact mul_nonneg (h i) ih

lemma positive_mul {J : Type*} {f : I → ℝ} {g : J → ℝ} {a b : ℝ} (h : HasSum f a) (k : HasSum g b)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ j, 0 ≤ g j) : HasSum (fun x : I × J => f x.1*g x.2) (a*b) :=
  h.mul k (h.summable.mul_of_nonneg k.summable hf hg)

lemma tuple_sum {f : I → ℝ} {r : ℝ} (h : ∀ i, 0 ≤ f i) (hs : HasSum f r) (n : ℕ) :
    HasSum (fun u : Fin n → I => ((List.ofFn u).map f).prod) (r^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => I)
    apply e.hasSum_iff.mp
    have he := positive_mul hs ih h (fun x => word_nonneg h (List.ofFn x))
    rw [pow_succ']
    convert he using 1
    ext u
    change ((List.ofFn (Fin.cons u.1 u.2)).map f).prod = _
    rw [List.ofFn_cons,List.map_cons,List.prod_cons]

theorem summable_words {f : I → ℝ} {r : ℝ} (h : ∀ i, 0 ≤ f i) (hs : HasSum f r) (hr : r < 1) :
    Summable (fun w : List I => (w.map f).prod) := by
  apply List.equivSigmaTuple.symm.summable_iff.mp
  change Summable (fun u : Σ n : ℕ, Fin n → I => ((List.ofFn u.2).map f).prod)
  apply (summable_sigma_of_nonneg (fun _ => word_nonneg h _)).mpr
  refine ⟨fun n => (tuple_sum h hs n).summable,?_⟩
  simp only [(tuple_sum h hs _).tsum_eq]
  exact summable_geometric_of_lt_one (hs.nonneg h) hr

theorem tsum_cons {f : List I → ℂ} (h : Summable f) (he : f [] = 0) :
    ∑' w, ∑' i, f (i::w) = ∑' w, f w := by
  let g := fun p : List I × I => p.2::p.1
  have hi : Function.Injective g := fun _ _ h => Prod.ext (List.cons.inj h).2 (List.cons.inj h).1
  have ht : Function.support f ⊆ range g := by
    rintro (_|⟨i,w⟩) hh
    · exact (hh he).elim
    exact ⟨(w,i),rfl⟩
  exact (h.comp_injective hi).tsum_prod.symm.trans (hi.tsum_eq ht)

end Hilbert16.Transfer.Cluster


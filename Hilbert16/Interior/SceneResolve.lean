module

public import Hilbert16.Interior.SceneNext

@[expose] public section

/-!
# Finite descent at any regular denominator (§12.20)

Each inner rescaling lowers the multiplicity or preserves
it with a bounded gain. In the latter case, a further
inner rescaling at multiplicity at least two necessarily
lowers the order. The drift at a moving center is retained
exactly at every stage.
-/

noncomputable section
open Set Filter
open scoped Topology ComplexConjugate
namespace Hilbert16.Interior.Scene
open Scalar Dulac

variable {α : Type} (U : Generic α) (V : α → Plane → Plane)

structure Regular where
  m : ℕ
  A : Field U m
  node : A.Node
  motion : A.trueFor V
  simple : poly node.n node.y ≠ 0 ∨ deriv (poly node.n) node.y ≠ 0

structure Annular where
  m : ℕ
  A : Field U m
  b : ScalarAt α
  hb : Expr U b
  real : ∀ᶠ z in U.line, conj (b z) = b z
  j : Fin m
  positive : 0 < j.val
  data : A.Depressed j
  small : A.negligible b j
  motion : equation V A.clock A.state (A.withDrift b) A.valid

def resolved := Nonempty (Regular U V) ∨ Nonempty (Annular U V)

namespace Field
variable {U V} {m : ℕ} {A : Field U m} (N : Node A)

def weight (A : Field U m) (i : Fin (m+1)) : ℕ := by
  classical
  exact 2*i.val + if A.bounded then 0 else 1

theorem Node.step {i : Fin (m+1)} (ho : Order (shift N.n N.y) i) (ht : A.trueFor V) :
    resolved U V ∨ ∃ (n : ℕ) (B : Field U n) (L : Node B) (k : Fin (n+1)), B.trueFor V ∧
      Order (shift L.n L.y) k ∧ B.weight k < A.weight i := by
  classical
  rcases Fin.eq_zero_or_eq_succ i with rfl|⟨j,rfl⟩
  · exact .inl (.inl ⟨⟨m,A,N,ht,.inl (by simpa only [shift_zero] using ho.active)⟩⟩)
  by_cases hj : 0 < j.val
  swap
  · have h₀ : j.castSucc = 0 := Fin.ext (Nat.eq_zero_of_not_pos hj)
    have hd := (shift_rate N.n j (↑N.y:ℂ)).deriv
    simp only [h₀,shift_zero] at hd
    have he : deriv (poly N.n) N.y ≠ 0 := by
      rw [hd]
      exact mul_ne_zero (by simp [Nat.eq_zero_of_not_pos hj]) ho.active
    exact .inl (.inl ⟨⟨m,A,N,ht,.inr he⟩⟩)
  obtain ⟨c,hc,hh,⟨D⟩⟩ := N.depress hj ho
  let B := A.centered hc
  let b := A.drift c
  have hb := A.expr_drift hc
  have hr := A.real_drift (c := c)
  have he := A.centering hc ht hh
  by_cases hp : Tendsto b U.line (𝓝 0)
  swap
  · obtain ⟨K,L,hK,hl⟩ := D.fast hb hr hp he
    exact .inl (.inl ⟨⟨m,K,L,hK,.inl hl⟩⟩)
  rcases D.locate hb hp with ht'|hh'
  · exact .inl (.inr ⟨⟨m,B,b,hb,hr,j,hj,D,ht',he⟩⟩)
  obtain ⟨S⟩ := hh'
  obtain ⟨L,hn,hd⟩ := S.node D hj hb hr
  obtain ⟨l,K,M,k,hk,hm,hl⟩ := L.next hj hn hd (S.rescale hb hr he)
  refine .inr ⟨l,K,M,k,hk,hm,?_⟩
  rcases hl with hl|⟨hl,hb',hg⟩
  · simp only [weight,Fin.val_succ]
    split_ifs <;> omega
  have ha : ¬ A.bounded := by
    rintro ⟨r,hr⟩
    exact hg (S.small_gain hj hr)
  simp [weight,hb',ha,hl]

include N in
theorem Node.resolve (ht : A.trueFor V) : resolved U V := by
  have H (d : ℕ) : ∀ (m : ℕ) (A : Field U m) (N : Node A) (i : Fin (m+1)),
      A.weight i = d → Order (shift N.n N.y) i → A.trueFor V → resolved U V := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro m A N i hi ho ht
      rcases N.step ho ht with hh|⟨k,B,L,j,hb,ho,hm⟩
      · exact hh
      exact ih _ (hm.trans_eq hi) k B L j rfl ho hb
  obtain ⟨i,hi⟩ := exists_order (shift_nonzero N.nonzero N.y)
  exact H _ _ A N i rfl hi ht

end Field
end Hilbert16.Interior.Scene


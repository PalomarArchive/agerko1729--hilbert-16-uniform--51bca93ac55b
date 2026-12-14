module

public import Hilbert16.Flags.Surrogate

@[expose] public section

/-!
# Comparing two approximate roots of the frozen surrogate

Both residuals are evaluated at the same monomial. Each nonlinear
difference and each perturbed linear difference gains a fixed
positive rate. Applying the unperturbed inverse Jacobian improves
the rate of the root difference by that amount. Finitely many
iterations reach the accuracy of the residuals.
-/

noncomputable section
namespace Hilbert16.Flags

/-- A multiplicative filtration by lower bounds for decay rates. -/
structure Grade (T : Type*) [CommRing T] where
  holds : ℝ → T → Prop
  weaken : ∀ {a b t}, holds a t → b ≤ a → holds b t
  zero : ∀ a, holds a 0
  one : holds 0 1
  add : ∀ {a u v}, holds a u → holds a v → holds a (u+v)
  neg : ∀ {a u}, holds a u → holds a (-u)
  mul : ∀ {a b u v}, holds a u → holds b v → holds (a+b) (u*v)

namespace Grade
variable {I T : Type*} [CommRing T] (G : Grade T) {a b c : ℝ} {u v : T}

theorem sub (hu : G.holds a u) (hv : G.holds a v) : G.holds a (u-v) := by
  rw [sub_eq_add_neg]
  exact G.add hu (G.neg hv)

theorem left (hu : G.holds 0 u) (hv : G.holds a v) : G.holds a (u*v) := by
  simpa only [zero_add] using G.mul hu hv

theorem right (hu : G.holds a u) (hv : G.holds 0 v) : G.holds a (u*v) := by
  simpa only [add_zero] using G.mul hu hv

theorem sum {W : Finset I} {f : I → T} (h : ∀ i ∈ W, G.holds a (f i)) :
    G.holds a (∑ i ∈ W, f i) := by
  classical
  induction W using Finset.induction with
  | empty => simpa using G.zero a
  | insert i W hi ih =>
    rw [Finset.sum_insert hi]
    exact G.add (h _ (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable {x y : I → T}

theorem word (hx : ∀ i, G.holds 0 (x i)) (w : List I) : G.holds 0 (w.map x).prod := by
  induction w with
  | nil => exact G.one
  | cons i w ih => exact G.left (hx i) ih

theorem difference (hx : ∀ i, G.holds 0 (x i)) (hy : ∀ i, G.holds 0 (y i))
    (hd : ∀ i, G.holds a (x i - y i)) (w : List I) :
    G.holds a ((w.map x).prod - (w.map y).prod) := by
  induction w with
  | nil => simpa using G.zero a
  | cons i w ih =>
    have H := G.add (G.right (hd i) (G.word hx w)) (G.left (hy i) ih)
    simpa only [List.map_cons,List.prod_cons,sub_mul,mul_sub,sub_add_sub_cancel] using H

theorem difference_gain {δ : ℝ} (hδ : 0 ≤ δ) (hx : ∀ i, G.holds δ (x i))
    (hy : ∀ i, G.holds δ (y i)) (hd : ∀ i, G.holds a (x i - y i)) (w : List I)
    (hu : G.holds 0 u) (hw : ∀ i, w = [i] → G.holds δ u) :
    G.holds (a+δ) (u * (w.map x).prod - u * (w.map y).prod) := by
  rw [← mul_sub]
  have h₁ (i) := G.weaken (hx i) hδ
  have h₂ (i) := G.weaken (hy i) hδ
  cases w with
  | nil => simpa using G.zero (a+δ)
  | cons i w =>
    cases w with
    | nil =>
      simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
      rw [add_comm]
      exact G.mul (hw i rfl) (hd i)
    | cons j w =>
      apply G.left hu
      have H := G.mul (hy i) (G.difference h₁ h₂ hd (j :: w))
      rw [add_comm δ] at H
      have H' := G.add (G.mul (hd i) (G.right (hx j) (G.word h₁ w))) H
      simpa only [List.map_cons,List.prod_cons,sub_mul,mul_sub,sub_add_sub_cancel] using H'

variable [Fintype I]

theorem mulVec (J : Matrix I I T) (hJ : ∀ i j, G.holds 0 (J i j))
    (hx : ∀ i, G.holds a (x i)) (i : I) : G.holds a (J.mulVec x i) :=
  G.sum fun j _ => G.left (hJ i j) (hx j)

def polyValue (J : Matrix I I T) (W : Finset (List I)) (B : I → List I → T)
    (x : I → T) (i : I) : T :=
  J.mulVec x i + ∑ w ∈ W, B i w * (w.map x).prod

variable [DecidableEq I] (J A : Matrix I I T) (W : Finset (List I)) (B : I → List I → T)

theorem compare {δ : ℝ} (hδ : 0 < δ) (hJ : A * J = 1) (hA : ∀ i j, G.holds 0 (A i j))
    (hB : ∀ i w, w ∈ W → G.holds 0 (B i w))
    (hl : ∀ i j, [j] ∈ W → G.holds δ (B i [j]))
    (hx : ∀ i, G.holds δ (x i)) (hy : ∀ i, G.holds δ (y i))
    (hr : ∀ i, G.holds a (polyValue J W B x i - polyValue J W B y i)) :
    ∀ i, G.holds a (x i - y i) := by
  have step (b c : ℝ) (hc : c ≤ a) (hc' : c ≤ b+δ)
      (hb : ∀ i, G.holds b (x i-y i)) : ∀ i, G.holds c (x i-y i) := by
    have hgain (i : I) (w : List I) (hw : w ∈ W) :
        G.holds c (B i w * (w.map x).prod - B i w * (w.map y).prod) := by
      apply G.weaken _ hc'
      apply G.difference_gain hδ.le hx hy hb w (hB i w hw)
      rintro j rfl
      exact hl i j hw
    have hlinear (i : I) : G.holds c (J.mulVec (x-y) i) := by
      have H := G.sub (G.weaken (hr i) hc) (G.sum (hgain i))
      rw [Matrix.mulVec_sub,Pi.sub_apply]
      rw [Finset.sum_sub_distrib,polyValue,polyValue] at H
      convert H using 1
      abel
    intro i
    have H := G.mulVec A hA hlinear i
    rwa [Matrix.mulVec_mulVec,hJ,Matrix.one_mulVec,Pi.sub_apply] at H
  have H (k : ℕ) (c : ℝ) (hca : c ≤ a) (hck : c ≤ k*δ) : ∀ i, G.holds c (x i-y i) := by
    induction k generalizing c with
    | zero =>
      simp only [Nat.cast_zero,zero_mul] at hck
      exact fun i => G.weaken (G.sub (hx i) (hy i)) (hck.trans hδ.le)
    | succ k ih =>
      apply step (c-δ) c hca (by linarith)
      refine ih _ (by linarith) ?_
      rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul] at hck
      linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (a / δ)
  exact H k _ le_rfl ((div_lt_iff₀ hδ).mp hk).le

end Grade
end Hilbert16.Flags

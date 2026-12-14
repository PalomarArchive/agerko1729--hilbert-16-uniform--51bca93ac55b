module

public import Hilbert16.Interior.Radius

@[expose] public section

/-!
# The far and comparable regimes (§12.19)

The splitting tests and the exponents of their radii are
independent of the far factor. In the far regime both the
numerator and each pole factor have a dominant monomial.
-/

noncomputable section
open Set
namespace Hilbert16.Interior.Poles
open Scalar Base

variable {m : ℕ} {ε : ℝ}

def Comparable (H a b : ℝ) := a ≤ H*b ∧ b ≤ H*a

private theorem compare_power {x y H : ℝ} {n : ℕ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hc : 1 ≤ H) (hn : 0 < n) (he : x^n ≤ H*y^n) : x ≤ H*y := by
  refine (pow_le_pow_iff_left₀ hx (mul_nonneg (zero_le_one.trans hc) hy) hn.ne').mp ?_
  rw [mul_pow]
  refine he.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hy _))
  simpa using (pow_le_pow_right₀ hc hn)

theorem comparable_terms {a : Coeff m} {u H : ℝ} (hu : 0 < u) (hc : 1 ≤ H)
    {i j : Fin (m+1)} (hij : i < j) (hi : a i ≠ 0) (hj : a j ≠ 0)
    (he : Comparable H (‖a i‖*u^i.val) (‖a j‖*u^j.val)) :
    Comparable H u (rootScale a i j) := by
  let n := j.val-i.val
  let s := rootScale a i j
  let k := ‖a j‖*u^i.val
  have hn : 0 < n := by unfold n; omega
  have h := div_pos (norm_pos_iff.mpr hi) (norm_pos_iff.mpr hj)
  have hs : 0 < s := Real.rpow_pos_of_pos h _
  have he' : s^n = ‖a i‖/‖a j‖ := Real.rpow_inv_natCast_pow h.le hn.ne'
  have hk : 0 < k := mul_pos (norm_pos_iff.mpr hj) (pow_pos hu _)
  have h₁ : ‖a i‖*u^i.val = s^n*k := by
    simp only [k,he',← mul_assoc,div_mul_cancel₀ _ (norm_pos_iff.mpr hj).ne']
  have h₂ : ‖a j‖*u^j.val = u^n*k := by
    rw [show j.val = n+i.val by unfold n; omega,pow_add]
    unfold k
    ring
  rw [Comparable,h₁,h₂,← mul_assoc H,← mul_assoc H] at he
  exact ⟨compare_power hu.le hs.le hc hn (le_of_mul_le_mul_right he.2 hk),
    compare_power hs.le hu.le hc hn (le_of_mul_le_mul_right he.1 hk)⟩

structure Dominant (a : Coeff m) (u H : ℝ) (i : Fin (m+1)) : Prop where
  alive : a i ≠ 0
  small : ∀ j, j ≠ i → H*(‖a j‖*u^j.val) ≤ ‖a i‖*u^i.val

theorem dominates {a : Coeff m} (ha : a ≠ 0) {u H : ℝ} (hu : 0 < u) (hc : 1 ≤ H)
    (hh : ∀ i j, i < j → ¬ Comparable H u (rootScale a i j)) :
    ∃ i, Dominant a u H i := by
  let f := fun i => ‖a i‖*u^i.val
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have hn : a i ≠ 0 := by
    intro h
    apply ha
    funext j
    have he := hi j (Finset.mem_univ _)
    simp only [f,h,norm_zero,zero_mul] at he
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_left he (pow_pos hu _))
  refine ⟨i,hn,fun j hj => ?_⟩
  by_cases h : a j = 0
  · simp [h]; positivity
  by_contra! he
  have he' := (hi j (Finset.mem_univ _)).trans (le_mul_of_one_le_left (show 0 ≤ f i by unfold f; positivity) hc)
  rcases lt_or_gt_of_ne hj with h₁|h₁
  · exact hh j i h₁ (comparable_terms hu hc h₁ h hn ⟨he',he.le⟩)
  exact hh i j h₁ (comparable_terms hu hc h₁ hn h ⟨he.le,he'⟩)

inductive Test (m : ℕ)
  | pole (i : Fin (m+1))
  | num (i j : Fin (m+1))
  deriving Fintype

def Test.radius (A : Code m ε) (r : Ray m) : Test m → Radius (Connector.Data m)
  | .pole i => A.radius (.pole r i)
  | .num i j => (A.radius (.num r i)).ratio (A.radius (.num r j)) (j.val-i.val)

variable {p : Connector.Data m} {I : Set ℝ} {A : Code m ε} (B : Slice p I A)

def rawNum (A : Code m ε) (p : Connector.Data m) (r : Ray m) (x : ℝ) (i) := A.bare p x (.num r i)
def rawPole (A : Code m ε) (p : Connector.Data m) (r : Ray m) (x : ℝ) (i) := A.bare p x (.pole r i)

theorem Test.num_eq {x : ℝ} (hx : x ∈ A.region p) (r : Ray m) (i j : Fin (m+1)) :
    (Test.radius A r (.num i j)).eval p (A.clock p x) = rootScale (rawNum A p r x) i j := by
  have ht : 0 < A.clock p x := hx.1
  rw [radius,Radius.eval_ratio _ _ _ _ ht,Label.eval_radius _ _ hx,Label.eval_radius _ _ hx]
  rfl

def Far (A : Code m ε) (p : Connector.Data m) (r : Ray m) (x u H : ℝ)
    (i : Fin (m+1)) (large : Fin (m+1) → Bool) :=
  Dominant (rawNum A p r x) u H i ∧ ∀ j,
    if large j then H*u ≤ ‖rawPole A p r x j‖ else H*‖rawPole A p r x j‖ ≤ u

theorem split {x u H : ℝ} (hx : x ∈ A.region p) (hu : 0 < u) (hH : 1 ≤ H) (r : Ray m) :
    rawNum A p r x = 0 ∨ (∃ t : Test m, Comparable H u ((t.radius A r).eval p (A.clock p x))) ∨
      ∃ i large, Far A p r x u H i large := by
  classical
  by_cases he : rawNum A p r x = 0
  · exact Or.inl he
  right
  by_cases hh : ∃ t : Test m, Comparable H u ((t.radius A r).eval p (A.clock p x))
  · exact Or.inl hh
  right
  push Not at hh
  obtain ⟨i,hi⟩ := dominates he hu hH (fun j k _ => by rw [← Test.num_eq hx]; exact hh (.num j k))
  refine ⟨i,fun j => decide (H*u ≤ ‖rawPole A p r x j‖),hi,fun j => ?_⟩
  by_cases h : H*u ≤ ‖rawPole A p r x j‖
  · simp [h]
  simp only [h,decide_false,Bool.false_eq_true,↓reduceIte]
  by_contra! ha
  have hc := hh (.pole j)
  rw [Test.radius,Label.eval_radius _ _ hx] at hc
  exact hc ⟨ha.le,le_of_not_ge h⟩

end Hilbert16.Interior.Poles

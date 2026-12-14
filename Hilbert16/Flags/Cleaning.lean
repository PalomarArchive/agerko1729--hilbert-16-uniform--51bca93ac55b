module

public import Hilbert16.Flags.CommonBox
public import Hilbert16.Flags.FormalDerivative

@[expose] public section

/-!
# One triangular inverse for the negative children (Lemma 7.35)

The inverse is a finite polynomial of degree at most the maximum
derivative order. It incurs a subexponential loss, so the whole
finite system retains every strictly smaller rate uniformly.
-/

noncomputable section
open Filter Function Topology
namespace Hilbert16.Flags
namespace Cleaning
variable {I T : Type*} [Fintype I] [DecidableEq I] [CommRing T]
  (depth : I → ℕ) (N : Matrix I I T)

theorem zero_power (hn : ∀ i j, depth i ≤ depth j → N i j = 0)
    (m : ℕ) (i j : I) (h : depth i < m) : (N^m) i j = 0 := by
  induction m generalizing i with
  | zero => omega
  | succ m ih =>
    rw [pow_succ',Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro t _
    rcases le_or_gt (depth i) (depth t) with hh | hh
    · rw [hn i t hh,zero_mul]
    · rw [ih t (by omega),mul_zero]

def inverse (k : ℕ) := ∑ m ∈ Finset.range (k+1), (-N)^m

theorem inverse_mul (hn : ∀ i j, depth i ≤ depth j → N i j = 0) {k : ℕ}
    (hk : ∀ i, depth i ≤ k) : inverse N k * (1+N) = 1 := by
  have hneg (i j) (h : depth i ≤ depth j) : (-N) i j = 0 := by simp [hn i j h]
  have hz : (-N)^(k+1) = 0 := by
    ext i j
    exact zero_power depth _ hneg _ i j (Nat.lt_succ_of_le (hk i))
  simpa only [inverse,sub_neg_eq_add,hz,sub_zero] using geom_sum_mul_neg (-N) (k+1)

theorem inverse_slow (G : Grade T) (hs : ∀ i j, G.holds 0 (N i j)) (k : ℕ) :
    ∀ i j, G.holds 0 (inverse N k i j) := by
  have h (m : ℕ) : ∀ i j, G.holds 0 (((-N)^m) i j) := by
    induction m with
    | zero =>
      intro i j
      rw [pow_zero,Matrix.one_apply]
      split
      · exact G.one
      · exact G.zero 0
    | succ m ih =>
      intro i j
      rw [pow_succ,Matrix.mul_apply]
      exact G.sum fun t _ => G.left (ih i t) (G.neg (hs t j))
  intro i j
  rw [inverse,Matrix.sum_apply]
  exact G.sum fun m _ => h m i j

theorem solve (G : Grade T) {k : ℕ} (hk : ∀ i, depth i ≤ k)
    (hn : ∀ i j, depth i ≤ depth j → N i j = 0) (hs : ∀ i j, G.holds 0 (N i j))
    {X Y : I → T} (he : Y = X + N.mulVec X) {a : ℝ} (hy : ∀ i, G.holds a (Y i)) :
    X = (inverse N k).mulVec Y ∧ ∀ i, G.holds a (X i) := by
  have H : Y = (1+N).mulVec X := by rw [Matrix.add_mulVec,Matrix.one_mulVec,he]
  have ht : (inverse N k).mulVec Y = X := by
    rw [H,Matrix.mulVec_mulVec,inverse_mul depth N hn hk,Matrix.one_mulVec]
  exact ⟨ht.symm,ht ▸ G.mulVec _ (inverse_slow N G hs k) hy⟩

variable {ι : Type*} {l : Filter ι} {V R : ι → ℝ}

def pointGrade (hV : Tendsto V l atTop) : Grade (ι → ℂ) where
  holds := Implicit.Rate l V
  weaken := Implicit.Rate.weaken
  zero _ := Implicit.Rate.zero (Eventually.of_forall fun _ => rfl)
  one := Implicit.Rate.const hV 1
  add h h' := h.add h' hV
  neg h := h.neg
  mul h h' := h.product h' (Eventually.of_forall fun _ => norm_mul_le _ _)

theorem delete (hV : Tendsto V l atTop) (N : Matrix I I (ι → ℂ))
    {k : ℕ} (hk : ∀ i, depth i ≤ k)
    (hn : ∀ i j, depth i ≤ depth j → N i j = 0)
    (hs : ∀ i j, Implicit.Rate l V 0 (N i j))
    {X Y : I → ι → ℂ} (he : ∀ i, Y i =ᶠ[l] (X + N.mulVec X) i)
    {a M : ℝ} (ha : 0 < a) (hy : ∀ i, Implicit.Rate l V a (Y i))
    (W : I → ι → ℂ) (hw : ∀ i, Implicit.Rate l V (-a/4) (W i))
    (hM : ∀ᶠ t in l, M * R t ≤ a/2 * V t) :
    (∀ᶠ t in l, ∀ i, ‖X i t‖ ≤ Real.exp (-(a/2)*V t)) ∧
      ∀ᶠ t in l, ‖∑ i, W i t * X i t‖ ≤ Real.exp (-M * R t) := by
  let G := pointGrade hV
  have hx := (solve depth N G hk hn hs rfl (fun i => (hy i).congr (he i))).2
  have hsum : Implicit.Rate l V (-a/4+a) (∑ i, W i * X i) :=
    G.sum fun i _ => G.mul (hw i) (hx i)
  refine ⟨eventually_all.mpr (fun i => hx i (a/2) (half_lt_self ha)),?_⟩
  filter_upwards [hsum (a/2) (by linarith),hM] with t ht h
  simp only [Finset.sum_apply,Pi.mul_apply] at ht
  exact ht.trans (Real.exp_le_exp.mpr (by linarith))

end Cleaning

namespace Series
variable {n : ℕ} {R ι : Type*} [CommRing R] [Fintype ι]

theorem differentiate_zero_coeff (d : R →+ R) (m : ι → Exponent n →+ R)
    (A : ι → Series n R) (x : Series n R) (hA : ∀ j, (A j).Nonnegative) (hx : x.Nonnegative) :
    (differentiate d m A x).coeff 0 = d (x.coeff 0) := by
  rw [coeff_differentiate,add_eq_left]
  apply Finset.sum_eq_zero
  intro j _
  apply Finset.sum_eq_zero
  intro p hp
  obtain ⟨h₁,h₂,hh⟩ := mem_pairs.mp hp
  have he : p.2 = 0 := (add_eq_zero_iff_of_nonneg
    (le_of_not_gt fun h => h₁ (hA j _ h)) (le_of_not_gt fun h => h₂ (hx _ h))).mp hh |>.2
  simp [he]

end Series
end Hilbert16.Flags

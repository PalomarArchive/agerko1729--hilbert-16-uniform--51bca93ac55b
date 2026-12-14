module

public import Hilbert16.Transfer.Root.Paid
public import Hilbert16.Transfer.Sector.Mask

@[expose] public section

/-! Bounds after fixing the outer cutoff, before summation. -/

noncomputable section
namespace Hilbert16.Transfer.Sector.Root
open Set Filter Topology Function
variable {I Y : Type} {q Q z w : ℂ} {M b r s t x : ℝ} {σ : Bool}

open Law
namespace Site
variable (A : Site I) (p : Twig I) {v : Twig I} {i : I}
variable {C ε μ κ : ℝ} (B : Budget A.L ε μ)

open scoped Classical
def U (κ : ℝ) (w z : ℂ) := ∑' p, cut κ (A.N p) (A.term p w z)
def R (κ : ℝ) (w : ℂ) := ∑' v : I × Twig I,cut κ (A.N (.force v.1 v.2)) (A.rate v.1 v.2 w)
def RHS (w z : ℂ) := ∑' i, A.force i w z
def speedTerm (w z : ℂ) := (A.L.speed (A.L.degree p):ℂ)*A.term p w z
def reduced (w z : ℂ) := if A.L.degree p=1 then 0 else A.term p w z

lemma drop_seed : A.reduced p w z = A.term p w z - if p=.seed then z else 0 := by
  by_cases hp : p=.seed
  · simp [hp,reduced,degree]
  simp only [reduced,ite_eq_right hp,sub_zero]
  split_ifs with h
  · simp [term,A.coeff_null p h hp]
  rfl

@[simp] lemma N_force (i : I) : A.N (.force i p)=(A.L.pitch i).1+A.N p := rfl
@[simp] lemma N_branch (i : I) (v : Twig I) : A.N (.branch i p v)=A.N (.force i p)+A.N v := rfl
@[simp] lemma N_change : A.N (.alter p)=A.N p := by simp [N,level]

structure Point (κ C : ℝ) (w z : ℂ) : Prop extends A.Paid B C, A.Range C w where
  first : 1 ≤ κ
  last : κ ≤ 2*‖A.Q‖
  state : ‖z‖ ≤ 1

namespace Point
variable {B A} (h : A.Point B κ C w z)
include h

lemma general {y : ℂ} (hy : ‖y‖ ≤ (A.L.extent p+1)*‖A.coeff p w‖) : Mask κ (A.N p) y (A.cap p B) :=
  ⟨A.cap_pos p B,fun hq => hy.trans (h.toPaid.coeff p h.toRange (hq.le.trans h.last))⟩

lemma power (n : ℕ) : ‖z^n‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) h.state

lemma term_le : ‖A.term p w z‖ ≤ ‖A.coeff p w‖ := by
  rw [term,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (h.power _)

lemma term : Mask κ (A.N p) (A.term p w z) (A.cap p B) :=
  h.general p ((h.term_le p).trans (le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_left (Nat.cast_nonneg _))))

lemma reduced : Mask κ (A.N p) (A.reduced p w z) (A.cap p B) :=
  (h.term p).shrink (by unfold Site.reduced; split_ifs <;> simp)

lemma sharp : Mask κ (A.N p) (A.sharp p w z) (A.cap p B) := by
  apply h.general p
  rw [Site.sharp,norm_mul,norm_mul,Complex.norm_natCast]
  refine (mul_le_of_le_one_right (by positivity) (h.power _)).trans ?_
  exact mul_le_mul_of_nonneg_right (A.degree_le p) (norm_nonneg _)

lemma speed : Mask κ (A.N p) (A.speedTerm p w z) (A.cap p B) := by
  apply h.general p
  rw [speedTerm,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul (A.speed_le p) (h.term_le p) (norm_nonneg _) (by positivity)

lemma delta : Mask κ (A.N p) (A.delta p w z) (A.cap p B*‖A.δ*A.q‖) := by
  rw [show A.delta p w z=A.speedTerm p w z*(A.δ*A.q) by unfold Site.delta speedTerm; ring]
  exact (h.speed p).scale le_rfl

lemma force (i : I) : ‖A.force i w z‖ ≤ ε*B.V i*Real.exp (-((A.L.pitch i).1:ℝ)) := by
  rw [Site.force,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (h.power _)).trans (h.toPaid.part h.toRange i)

lemma active (i : I) : Mask κ (A.L.pitch i).1 (A.force i w z) (ε*B.V i) :=
  ⟨mul_nonneg B.pos.le (B.positive _),fun _ => h.force i⟩

lemma force_small (i : I) : ‖A.force i w z‖ ≤ B.V i :=
  ((h.force i).trans (mul_le_of_le_one_right (h.active i).pos
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _))))).trans
      (mul_le_of_le_one_left (B.positive _) B.small)

lemma rate (i : I) : Mask κ (A.N (.force i p)) (A.rate i p w) (A.cap (.force i p) B) :=
  ⟨A.cap_pos _ B,fun hm => h.toPaid.rate p h.toRange (hm.le.trans h.last)⟩

lemma sumU : HasSum (fun p => cut κ (A.N p) (A.term p w z)) (A.U κ w z) :=
  ((A.caps B).of_norm_bounded fun p => (h.term p).small).hasSum
lemma sumRHS : HasSum (fun i => A.force i w z) (A.RHS w z) :=
  (B.sums.of_norm_bounded h.force_small).hasSum
lemma rhs_le : ‖A.RHS w z‖ ≤ 1/8 :=
  (h.sumRHS.norm_le_of_bounded B.sums.hasSum h.force_small).trans B.bound

end Point
end Site
end Hilbert16.Transfer.Sector.Root


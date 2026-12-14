module

public import Hilbert16.Transfer.Root.Relation

@[expose] public section

/-! A common mesh for the slow gains, fast gains, and signed
algebraic prefactors of the annular equation. -/

noncomputable section
namespace Hilbert16.Transfer.Sector.Annulus
open Set Filter Topology Function
variable {I Y : Type} {q Q z w : ℂ} {M b r s t x : ℝ} {σ : Bool}


structure Grid where
  s : ℝ
  K : ℕ
  D : ℕ
  pos : 0 < s
  small : s ≤ 1
  unit : s*D=1

structure Charge where
  high : ℕ := 0
  low : ℕ := 0
  left : ℕ := 0
  right : ℕ := 0
  a : ℕ := 0
  b : ℕ := 0
  up : ℕ := 0
  down : ℕ := 0
  deriving DecidableEq

namespace Charge
def plus (a b : Charge) : Charge := ⟨a.high+b.high,a.low+b.low,a.left+b.left,a.right+b.right,
  a.a+b.a,a.b+b.b,a.up+b.up,a.down+b.down⟩
def common (a : Charge) := min a.left a.right
def count (a : Charge) := a.left+a.right
def balanced (a : Charge) := a.left=a.right
instance (a : Charge) : Decidable a.balanced := inferInstanceAs (Decidable (a.left=a.right))
lemma count_plus (a b : Charge) : (a.plus b).count = a.count + b.count := by simp only [count,plus]; omega
lemma common_plus (a b : Charge) : a.common + b.common ≤ (a.plus b).common := by simp only [common,plus]; omega
lemma balance (a : Charge) : |(a.right:ℝ)-a.left| + 2*a.common = a.count := by
  unfold common count
  rcases le_total a.left a.right with h|h
  · rw [min_eq_left h,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)),Nat.cast_add]; ring
  rw [min_eq_right h,abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h)),Nat.cast_add]; ring
end Charge

namespace Grid
variable (G : Grid) (a c : Charge)

def speed := G.s*((a.right:ℝ)-a.left)
def first := (G.K*a.left:ℤ)-a.a
def last := (G.K*a.right:ℤ)-a.b
def shift := 96/G.s
def width := 2/G.s
def reach := 12*(G.K:ℝ)
def size := a.high+a.low+G.K*a.count+a.a+a.b+G.D*(a.up+a.down)

def shape : Profile where
  high := G.s*(a.high+2*G.K*(a.common:ℝ))+a.up
  low := G.s*(a.low+(a.a:ℝ)+a.b)+a.down
  fast := G.K*|G.speed a|
  hpos := by have := G.pos; positivity
  lpos := by have := G.pos; positivity
  fpos := by positivity

lemma total : (G.shape a).high+(G.shape a).fast=G.s*(a.high+G.K*(a.count:ℝ))+a.up := by
  simp only [shape,speed,abs_mul,abs_of_pos G.pos]
  rw [← a.balance]
  ring

lemma exponent : (G.shape a).exp=G.s*((a.high:ℝ)-a.low+G.first a+G.last a)+a.up-a.down := by
  have h := G.total a
  simp only [Profile.exp,shape,first,last,Charge.count,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Nat.cast_add] at h ⊢
  linear_combination h

lemma size_eq : (G.shape a).size=G.s*G.size a := by
  have h := G.total a
  simp only [Profile.size,shape,size,Nat.cast_add,Nat.cast_mul] at h ⊢
  linear_combination h - (a.up+a.down:ℝ)*G.unit

lemma merge : Profile.Merge (G.shape a) (G.shape c) (G.shape (a.plus c)) := by
  constructor
  · have he : (a.common:ℝ)+c.common ≤ (a.plus c).common := by exact_mod_cast a.common_plus c
    have h := mul_le_mul_of_nonneg_left he (show 0 ≤ G.s*2*G.K by have := G.pos; positivity)
    simp only [shape,Charge.plus,Nat.cast_add] at h ⊢
    linarith only [h]
  · simp only [shape,Charge.plus,Nat.cast_add]; ring
  have h := G.total (a.plus c)
  rw [Charge.count_plus] at h
  simp only [Charge.plus,Nat.cast_add] at h ⊢
  linear_combination G.total a + G.total c - h

lemma size_plus : G.size (a.plus c) = G.size a+G.size c := by
  unfold size; rw [Charge.count_plus]; simp only [Charge.plus]; ring

lemma space : Spacing G.s (G.shape a).exp := by
  refine ⟨G.pos,fun i hi => ?_⟩
  let j : ℤ := a.high-a.low+G.first a+G.last a+G.D*((a.up:ℤ)-a.down-i)
  have he : (G.shape a).exp-i=G.s*j := by
    simp only [exponent,j,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_natCast]
    linear_combination ((i:ℝ)+a.down-a.up)*G.unit
  have hn : j ≠ 0 := by intro h; rw [h,Int.cast_zero,mul_zero,sub_eq_zero] at he; exact hi he
  rw [he,abs_mul,abs_of_pos G.pos]
  apply le_mul_of_one_le_right G.pos.le
  exact_mod_cast (show (1:ℤ) ≤ |j| from abs_pos.mpr hn)

lemma gap (hn : ¬a.balanced) : G.s ≤ |G.speed a| := by
  rw [speed,abs_mul,abs_of_pos G.pos]
  apply le_mul_of_one_le_right G.pos.le
  have he : (a.right:ℤ)-a.left ≠ 0 := by unfold Charge.balanced at hn; omega
  exact_mod_cast (show (1:ℤ) ≤ |(a.right:ℤ)-a.left| from abs_pos.mpr he)

lemma flat (hn : a.balanced) : G.speed a=0 ∧ (G.shape a).fast=0 := by
  unfold Charge.balanced at hn
  simp [shape,speed,hn]

lemma room : 1 ≤ G.width ∧ 48*G.width ≤ G.shift := by
  unfold shift width
  constructor
  · rw [le_div_iff₀ G.pos]; linarith [G.small]
  exact le_of_eq (by ring)

lemma steep (hn : ¬a.balanced) :
    (G.shape a).Steep (half σ G.reach) G.shift (G.speed a) ∧ 2 ≤ G.width*|G.speed a| := by
  have ht (u : ℝ) (hu : 0 ≤ u) : u ≤ u/G.s*|G.speed a| := by
    rw [div_mul_eq_mul_div,le_div_iff₀ G.pos]
    exact mul_le_mul_of_nonneg_left (G.gap a hn) hu
  refine ⟨⟨(by unfold shift; linarith [ht 96 (by norm_num)]),?_⟩,ht 2 (by norm_num)⟩
  change 12*(G.K*|G.speed a|) ≤ max 1 G.reach*|G.speed a|
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)

end Grid
end Hilbert16.Transfer.Sector.Annulus

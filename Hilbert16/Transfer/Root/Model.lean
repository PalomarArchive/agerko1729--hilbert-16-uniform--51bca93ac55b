module

public import Hilbert16.Transfer.Root.Tree
public import Hilbert16.Transfer.Sector.Constant
public import Hilbert16.Transfer.Sector.Sum

@[expose] public section

/-! Rational profiles of the scalar equation and their
orders in the transport recursion. -/

noncomputable section
namespace Hilbert16.Transfer.Sector.Root
open Set Filter Topology Function
variable {I Y : Type} {q Q z w : ℂ} {M b r s t x : ℝ} {σ : Bool}


abbrev Pitch := ℕ × ℕ

structure Law (I : Type) where
  s : ℝ
  D : ℕ
  pos : 0 < s
  small : s ≤ 1
  unit : s*D=1
  slope : ℝ
  sign : |slope|=1
  pitch : I → Pitch
  order : I → ℕ
  active : ∀ i, 0 < (pitch i).1 + (pitch i).2

namespace Law
variable (L : Law I) {i : I} {v u : Pitch} {n : ℕ} {p : Twig I}

def shape (v : Pitch) : Profile :=
  ⟨L.s*v.1,L.s*v.2,0,mul_nonneg L.pos.le (Nat.cast_nonneg _),
    mul_nonneg L.pos.le (Nat.cast_nonneg _),le_rfl⟩

def level (L : Law I) : Twig I → Pitch
  | .seed => 0
  | .alter p => (0,L.D) + L.level p
  | .force i p => L.pitch i + L.level p
  | .branch i p q => L.pitch i + L.level p + L.level q

def degree (L : Law I) : Twig I → ℕ
  | .seed => 1
  | .alter p => L.degree p
  | .force i p => L.order i + (L.degree p - 1)
  | .branch _ _ q => L.degree q

def speed (n : ℕ) := L.slope*(n-1)

lemma gap (hn : n ≠ 1) : 1 ≤ |L.speed n| := by
  rw [speed,abs_mul,L.sign,one_mul]
  rcases lt_or_gt_of_ne hn with h|h
  · have : n=0 := by omega
    simp [this]
  have h' : (2:ℝ) ≤ n := by exact_mod_cast h
  linarith [le_abs_self ((n:ℝ)-1)]

lemma impulse (hn : L.degree (.force i p) ≠ 1) : (L.degree p:ℝ) ≤ 3*|L.speed (L.degree (.force i p))| := by
  have hg := L.gap hn
  have hi : L.degree p ≤ L.degree (.force i p) + 1 := by simp only [degree]; omega
  have hv : (L.degree p:ℝ) ≤ L.degree (.force i p) + 1 := by exact_mod_cast hi
  rw [speed,abs_mul,L.sign,one_mul] at hg ⊢
  linarith [le_abs_self ((L.degree (.force i p):ℝ)-1)]

lemma merge (v u : Pitch) : Profile.Merge (L.shape v) (L.shape u) (L.shape (v+u)) := by
  constructor <;> simp [shape,mul_add]

lemma space (v : Pitch) : Spacing L.s (L.shape v).exp := by
  refine ⟨L.pos,fun i hi => ?_⟩
  let j : ℤ := v.1-v.2-(i*L.D:ℕ)
  have he : (L.shape v).exp-i=L.s*j := by
    simp only [shape,Profile.exp,add_zero,j,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
    linear_combination (i:ℝ)*L.unit
  have hn : j ≠ 0 := by intro h; rw [h,Int.cast_zero,mul_zero,sub_eq_zero] at he; exact hi he
  rw [he,abs_mul,abs_of_pos L.pos]
  apply le_mul_of_one_le_right L.pos.le
  exact_mod_cast (show (1:ℤ) ≤ |j| from abs_pos.mpr hn)

lemma steep (v : Pitch) (hn : n ≠ 1) : (L.shape v).Steep (half σ b) 96 (L.speed n) := by
  have h := L.gap hn
  exact ⟨by linarith,by change 12*0 ≤ _; have := (half σ b).large; nlinarith⟩

end Law
end Hilbert16.Transfer.Sector.Root


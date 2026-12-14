module

public import Hilbert16.Transfer.Root.Point

@[expose] public section

/-! The growth of a transport tree is paid for by the
input Taylor radius. -/

noncomputable section
namespace Hilbert16.Transfer.Sector.Root
open Set Filter Topology Function
variable {I Y : Type} {q Q z w : ℂ} {M b r s t x : ℝ} {σ : Bool}

namespace Law
variable (L : Law I) {i : I} {v u : Pitch} {n : ℕ} {p r' : Twig I} {F : Kernel}


def price (i : I) := 1+(L.pitch i).1+(L.pitch i).2+L.order i

def extent (L : Law I) : Twig I → ℕ
  | .seed => 0
  | .alter p => 1+L.D+L.extent p
  | .force i p => L.price i+L.extent p
  | .branch i p q => 1+L.price i+L.extent p+L.extent q

lemma size_est (p : Twig I) : p.code.length ≤ L.extent p+1 ∧
    L.degree p ≤ L.extent p+1 ∧ (L.level p).1+(L.level p).2 ≤ L.extent p := by
  induction p <;> simp only [extent,degree,level,price,Twig.code,List.length_cons,List.length_nil,
    List.length_append,Prod.fst_add,Prod.snd_add,Prod.fst_zero,Prod.snd_zero] <;> omega

lemma amount_le (p : Twig I) : amount p ≤ (200*tax)*Real.exp (200*tax*L.extent p) := by
  have hp := tax_one
  apply le_trans (pow_le_pow_right₀ (by linarith : 1 ≤ 200*tax) (L.size_est p).1)
  rw [pow_succ',mul_comm (200*tax) (L.extent p : ℝ),Real.exp_nat_mul]
  gcongr
  linarith [Real.add_one_le_exp (200*tax)]

end Law

open Law
variable {L : Law I} {ε μ : ℝ}

structure Budget (L : Law I) (ε μ : ℝ) where
  V : I → ℝ
  positive : ∀ i, 0 ≤ V i
  sums : Summable V
  bound : ∑' i,V i ≤ 1/8
  pos : 0 < ε
  small : ε ≤ 1
  radius : 0 ≤ μ

namespace Budget
variable (B : Budget L ε μ) {d : ℂ} {a : I → ℂ}

def W := Twig.weight B.V
lemma total : (∀ p, 0 ≤ B.W p) ∧ Summable B.W ∧ ∑' p,B.W p ≤ 2 :=
  Twig.total B.V B.positive B.sums.hasSum B.bound
lemma nonneg (p) : 0 ≤ B.W p := B.total.1 p
lemma words : Summable B.W := B.total.2.1
lemma size : ∑' p,B.W p ≤ 2 := B.total.2.2

structure Ready (a : I → ℂ) (d : ℂ) : Prop where
  correction : ‖d‖*Real.exp (μ*(1+L.D)) ≤ ε*(1/8)
  letter : ∀ i, ‖a i‖*Real.exp (μ*(1+L.price i)) ≤ ε*(1/8)*B.V i

variable {B} (h : B.Ready a d)
include h

lemma Ready.force (i : I) : ‖a i‖*Real.exp (μ*L.price i) ≤ ε*B.V i := by
  have hv := B.positive i
  have hp := B.pos
  calc
    _ ≤ ‖a i‖*Real.exp (μ*(1+L.price i)) := by have := B.radius; gcongr; linarith
    _ ≤ ε*(1/8)*B.V i := h.letter i
    _ ≤ _ := by gcongr; linarith

def load (L : Law I) (μ : ℝ) (a : I → ℂ) (d : ℂ) (p : Twig I) :=
  ‖amp a d p‖*Real.exp (μ*L.extent p)

omit h in
lemma load_pos (p : Twig I) : 0 ≤ load L μ a d p := by unfold load; positivity

lemma Ready.paid (p : Twig I) :
    load L μ a d p ≤ 8*B.W p ∧ (p ≠ .seed → load L μ a d p ≤ 8*ε*B.W p) := by
  have hu (p : Twig I) (h : load L μ a d p ≤ 8*ε*B.W p) :
      load L μ a d p ≤ 8*B.W p ∧ (p ≠ .seed → load L μ a d p ≤ 8*ε*B.W p) :=
    ⟨h.trans (mul_le_mul_of_nonneg_right (by linarith [B.small]) (B.nonneg _)),fun _ => h⟩
  have hε := B.pos
  induction p with
  | seed => simp [W,load,amp,extent]
  | alter p ih =>
    apply hu
    have hh := mul_le_mul h.correction ih.1 (load_pos _) (by positivity)
    simp only [W,load,Twig.weight_change,extent,amp,Nat.cast_add,Nat.cast_one,norm_mul,mul_add,Real.exp_add] at hh ⊢
    convert hh using 1 <;> ring
  | force i p ih =>
    apply hu
    have hi := B.positive i
    have hh := mul_le_mul (h.force i) ih.1 (load_pos _) (by positivity)
    simp only [W,load,Twig.weight_force,extent,amp,Nat.cast_add,norm_mul,mul_add,Real.exp_add] at hh ⊢
    convert hh using 1 <;> ring
  | branch i p q hp hq =>
    apply hu
    have hi := B.positive i
    have hv := B.nonneg p
    have hh := mul_le_mul (mul_le_mul (h.letter i) hp.1 (load_pos _) (by positivity)) hq.1 (load_pos _) (by positivity)
    simp only [W,load,Twig.weight_branch,extent,amp,Nat.cast_add,Nat.cast_one,norm_mul,mul_add,Real.exp_add] at hh ⊢
    convert hh using 1 <;> ring

end Budget
end Hilbert16.Transfer.Sector.Root


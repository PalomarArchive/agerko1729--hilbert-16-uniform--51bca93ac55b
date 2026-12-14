module

public import Hilbert16.Transfer.Root.Range

@[expose] public section

/-! Summable majorants with exponential spare room in
the degree. -/

noncomputable section
namespace Hilbert16.Transfer.Sector.Root
open Set Filter Topology Function
variable {I Y : Type} {q Q z w : ℂ} {M b r s t x : ℝ} {σ : Bool}

open Law
namespace Site
variable (A : Site I) (p : Twig I) {v : Twig I} {i : I}
variable {C ε μ κ : ℝ} (B : Budget A.L ε μ)

open scoped Classical

abbrev N := (A.L.level p).1
def cap := (1600*tax*(if p=.seed then 1 else ε))*B.W p
lemma cap_pos : 0 ≤ A.cap p B := by
  have := tax_one; have := B.nonneg p; have := B.pos; unfold cap; split_ifs <;> positivity
lemma cap_le : A.cap p B ≤ 1600*tax*B.W p := by
  have := tax_one; have := B.nonneg p; have := B.small
  unfold cap; split_ifs
  · simp
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) B.small) (B.nonneg _)
lemma caps : Summable (fun p => A.cap p B) :=
  (B.words.mul_left _).of_nonneg_of_le (fun p => A.cap_pos p B) (fun p => A.cap_le p B)
lemma cap_size : ∑' p,A.cap p B ≤ 3200*tax := by
  refine ((A.caps B).tsum_le_tsum (fun p => A.cap_le p B) (B.words.mul_left _)).trans ?_
  rw [tsum_mul_left]
  linarith only [mul_le_mul_of_nonneg_left B.size (zero_le_one.trans tax_one)]
lemma index_le : A.N p ≤ A.L.extent p := by have := (A.L.size_est p).2.2; unfold N; omega
lemma degree_le : (A.L.degree p:ℝ) ≤ A.L.extent p+1 := by exact_mod_cast (A.L.size_est p).2.1
lemma speed_le : |A.L.speed (A.L.degree p)| ≤ A.L.extent p+1 := by
  rw [speed,abs_mul,A.L.sign,one_mul,abs_le]
  constructor <;> linarith [A.degree_le p,Nat.cast_nonneg (α:=ℝ) (A.L.degree p),Nat.cast_nonneg (α:=ℝ) (A.L.extent p)]

variable {B}
structure Paid (B : Budget A.L ε μ) (C : ℝ) : Prop where
  ready : B.Ready A.g A.δ
  rich : 2+200*tax+1000*C ≤ μ

namespace Paid
variable {A} (h : A.Paid B C)
include h

lemma value :
    (A.L.extent p + 1)*Real.exp (A.N p)*‖amp A.g A.δ p‖*amount p*Real.exp (1000*C*A.L.extent p) ≤ A.cap p B := by
  have ht := tax_one
  have hp := amount_pos p
  let x := (A.L.extent p:ℝ)
  have hx : 0 ≤ x := Nat.cast_nonneg _
  have hh : 200*tax*Budget.load A.L μ A.g A.δ p ≤ A.cap p B := by
    unfold cap
    split_ifs with hp
    · linarith only [mul_le_mul_of_nonneg_left (h.ready.paid p).1 (zero_le_one.trans ht)]
    linarith only [mul_le_mul_of_nonneg_left ((h.ready.paid p).2 hp) (zero_le_one.trans ht)]
  refine le_trans ?_ hh
  calc
    _ ≤ Real.exp x*Real.exp x*‖amp A.g A.δ p‖*((200*tax)*Real.exp (200*tax*x))*Real.exp (1000*C*x) := by
      gcongr
      · exact Real.add_one_le_exp x
      · exact Nat.cast_le.mpr (A.index_le p)
      exact A.L.amount_le p
    _ = 200*tax*‖amp A.g A.δ p‖*Real.exp ((2+200*tax+1000*C)*x) := by
      rw [show (2+200*tax+1000*C)*x=x+x+200*tax*x+1000*C*x by ring]
      simp only [Real.exp_add]; ring
    _ ≤ _ := by
      unfold Budget.load; rw [← mul_assoc]; gcongr
      exact h.rich

variable (hw : A.Range C w)
include hw

lemma kernel {K : Kernel} (hK : A.L.Guard A.side A.b (A.L.level p) K (amount p))
    (hm : (A.N p:ℝ) ≤ 2*‖A.Q‖) :
    (A.L.extent p+1)*‖A.u p * K.funOf w‖ ≤ A.cap p B*Real.exp (-(A.N p:ℝ)) := by
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),mul_right_comm]
  exact (mul_le_mul_of_nonneg_left (hw.envelope p hK hm) (by positivity)).trans
    ((le_of_eq (by ring)).trans (h.value p))

lemma coeff (hm : (A.N p:ℝ) ≤ 2*‖A.Q‖) :
    (A.L.extent p+1)*‖A.coeff p w‖ ≤ A.cap p B*Real.exp (-(A.N p:ℝ)) :=
  h.kernel p hw (A.L.parameter_guard _ _ p) hm

lemma rate (hm : (A.N (.force i p):ℝ) ≤ 2*‖A.Q‖) :
    ‖A.rate i p w‖ ≤ A.cap (.force i p) B*Real.exp (-(A.N (.force i p):ℝ)) :=
  (le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_left (Nat.cast_nonneg _))).trans
    (h.kernel _ hw (A.L.resonance_guard _ _ i p) hm)

lemma part (i : I) : ‖A.part i w‖ ≤ ε*B.V i*Real.exp (-((A.L.pitch i).1:ℝ)) := by
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_right (hw.part i) (Real.exp_pos _).le).trans (le_trans ?_ (h.ready.force i))
  rw [mul_assoc,← Real.exp_add]
  have ht : (A.L.pitch i).1 + (A.L.pitch i).2 ≤ A.L.price i := by unfold Law.price; omega
  have hh : ((A.L.pitch i).1:ℝ) + (A.L.pitch i).2 ≤ A.L.price i := by exact_mod_cast ht
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  have hu : 1+1000*C ≤ μ := by linarith [tax_one,h.rich]
  linarith only [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) (A.L.price i)),
    mul_le_mul_of_nonneg_left hh (zero_le_one.trans hw.one),hh,Nat.cast_nonneg (α:=ℝ) (A.L.pitch i).2]

end Paid
end Site
end Hilbert16.Transfer.Sector.Root


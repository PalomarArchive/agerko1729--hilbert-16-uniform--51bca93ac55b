module

public import Hilbert16.Transfer.Residue.Principal

@[expose] public section

/-! The cost of deletion near a selected charge is a fixed
power of the inverse pole distance. Large orders always admit
a separation proportional to the order. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type*}
open scoped Classical
namespace Residue
variable {u v : Charge} {n : ℕ}

variable {A : ℝ}
open Rates (order)

def Spread (A : ℝ) (c : ℂ) (l : List Charge) :=
  ∀ b k, (b::k).Subperm l → ∃ a ∈ b::k, A*k.length ≤ ‖value a c‖

lemma Spread.mono (h : Spread A c l) (hk : k.Subperm l) : Spread A c k :=
  fun _ _ ht => h _ _ (ht.trans hk)

structure Cost (A : ℝ) where
  N : ℕ
  bonus : ℝ
  pos : 0 < A
  count : 0 < N
  large : 1 ≤ bonus

namespace Cost
variable (G : Cost A)

def price (n : ℕ) := margin A * (if n < G.N then G.bonus else 1)
def norming (n : ℕ) := G.bonus^(min n G.N) * (margin A^n/n.factorial)
def constant := G.bonus^G.N

lemma one : 1 ≤ G.constant := one_le_pow₀ G.large

lemma base (n) : margin A^n/n.factorial ≤ G.norming n :=
  le_mul_of_one_le_left (div_nonneg (pow_nonneg (margin_pos _).le _) (by positivity)) (one_le_pow₀ G.large)

lemma upper {M : ℝ} (hM : margin A ≤ M) (n) : G.norming n ≤ G.constant*(M^n/n.factorial) := by
  have hA := margin_pos A
  have hp := G.large
  unfold norming constant
  gcongr
  exact min_le_right _ _

lemma positive (n) : 0 < G.norming n := by
  have := margin_pos A
  exact (lt_of_lt_of_le (by positivity) (G.base n))

lemma step (n : ℕ) : G.norming (n+1) = G.norming n * G.price n / ((n:ℝ)+1) := by
  simp only [norming,price,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  split_ifs with h
  · rw [min_eq_left (by omega),min_eq_left h.le,pow_succ,← div_div]
    ring
  rw [min_eq_right (by omega),min_eq_right (by omega),← div_div]
  ring

def Safe (u : Charge) (c : ℂ) (l : List Charge) :=
  ‖value u c‖ ≤ A*G.N/2 ∧ ∀ b ∈ l, b ≠ u → 2*G.N ≤ ‖value b c-value u c‖ * margin A * G.bonus

variable {G}

lemma Safe.mono (h : G.Safe u c l) (hk : k.Subperm l) : G.Safe u c k :=
  ⟨h.1,fun _ ht => h.2 _ (hk.subset ht)⟩

lemma Safe.ne (h : G.Safe u c l) (hb : b ∈ l) (he : b ≠ u) : value b c ≠ value u c := by
  intro hf
  have ht := h.2 _ hb he
  rw [hf,sub_self,norm_zero,zero_mul,zero_mul] at ht
  linarith [show (0:ℝ) < G.N from Nat.cast_pos.mpr G.count]

lemma Safe.reg (h : G.Safe u c l) (hb : b ∈ l) : regular u c b := by
  by_cases he : b=u
  · exact Or.inl he.symm
  exact Or.inr (h.ne hb he)

structure Pair (G : Cost A) (u : Charge) (c : ℂ) (l : List Charge) where
  b : Charge
  tail : List Charge
  perm : l.Perm (u::b::tail)
  gap : 2*((tail.length:ℝ)+1) ≤ ‖value b c-value u c‖*G.price tail.length

lemma Safe.pair (h : G.Safe u c l) (hs : Spread A c l) (hu : u ∈ l) (hm : ∃ b ∈ l, b ≠ u) :
    Nonempty (G.Pair u c l) := by
  have hA := G.pos
  by_cases he : order l ≤ G.N
  · obtain ⟨b,hb,hv⟩ := hm
    obtain ⟨k,hk⟩ := separate hu hb hv
    have ht : k.length < G.N := by unfold order at he; rw [hk.length_eq] at he; simp only [List.length_cons] at he; omega
    refine ⟨⟨b,k,hk,?_⟩⟩
    rw [price,ite_eq_left ht,← mul_assoc]
    have hv' : (k.length:ℝ)+1 ≤ G.N := by exact_mod_cast ht
    linarith [h.2 _ hb hv]
  have hn := Nat.lt_of_not_ge he
  obtain ⟨a,v,rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hu)
  obtain ⟨b,hb,hv⟩ := hs _ _ (.refl _)
  change G.N < v.length at hn
  have ht : A*G.N < A*v.length := mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hn) hA
  have hg : A*v.length/2 < ‖value b c-value u c‖ := by
    linarith [h.1,norm_sub_norm_le (value b c) (value u c)]
  have he : b ≠ u := by rintro rfl; simp only [sub_self,norm_zero] at hg; exact hg.not_ge (by positivity)
  obtain ⟨k,hk⟩ := separate hu hb he
  have hi : v.length=k.length+1 := by simpa using hk.length_eq
  refine ⟨⟨b,k,hk,?_⟩⟩
  rw [price,ite_eq_right (by omega),mul_one]
  calc
    _ = A*v.length/2*(4/A) := by rw [hi,Nat.cast_add,Nat.cast_one]; field_simp; ring
    _ ≤ ‖value b c-value u c‖*margin A := mul_le_mul hg.le (le_max_right _ _) (by positivity) (norm_nonneg _)

end Cost
end Residue
end Hilbert16.Transfer.Cluster


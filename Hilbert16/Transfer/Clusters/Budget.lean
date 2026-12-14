module

public import Hilbert16.Transfer.Clusters.Alphabet

@[expose] public section

/-! Word coefficients in the scalar transport equation. State
differentiations cost at most an exponential in the degrees after
the factorial gained from the clusters. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type*}
namespace Letters
variable (L : Letters I)

def coeff (L : Letters I) (g : I → ℂ) : List I → ℂ
  | [] => 1
  | i::w => (L.order w:ℂ)*g i*L.coeff g w

def size (w : List I) := (w.map L.degree).sum + 1

@[simp] lemma size_cons (i) (w) : L.size (i::w) = L.degree i + L.size w := by simp [size,add_assoc]

lemma one_size (w) : 1 ≤ L.size w := Nat.le_add_left _ _
lemma size_order (w) : L.order w ≤ L.size w := by
  induction w with
  | nil => exact le_rfl
  | cons i w ih => rw [size_cons,order]; omega

structure Budget (L : Letters I) (A M : ℝ) where
  pos : 0 < A
  large : margin A ≤ M
  weight : I → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  sum : Summable weight
  small : ∑' i, weight i < 1

namespace Budget
variable {L} {A M : ℝ} (H : L.Budget A M) {g : I → ℂ}

def Fits (g : I → ℂ) := ∀ i, ‖g i‖*M*Real.exp (2*L.degree i) ≤ H.weight i

def weightOf (w : List I) := Real.exp 2 * (w.map H.weight).prod

lemma wpos (w) : 0 ≤ H.weightOf w := mul_nonneg (Real.exp_pos _).le (word_nonneg H.nonneg w)
include H in
lemma one_le : 1 ≤ M := (margin_ge A).trans H.large
include H in
lemma mpos : 0 < M := (margin_pos _).trans_le H.large
lemma summable : Summable H.weightOf := (summable_words H.nonneg H.sum.hasSum H.small).mul_left _

lemma wcons (i) (w) : H.weightOf (i::w) = H.weight i*H.weightOf w := by simp [weightOf,mul_left_comm]

lemma fit_one (hg : H.Fits g) (i : I) : ‖g i‖ ≤ H.weight i := by
  have hp := H.mpos
  exact ((le_mul_of_one_le_right (norm_nonneg _) H.one_le).trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr (by positivity)))).trans (hg i)

lemma factors (hg : H.Fits g) (w : List I) :
    ‖L.coeff g w‖*M^w.length*Real.exp (2*L.size w) ≤ (L.size w:ℝ)^w.length*H.weightOf w := by
  have hp := H.mpos
  induction w with
  | nil => simp [coeff,size,weightOf]
  | cons i w ih =>
    have hv := H.nonneg i
    have hw := H.wpos w
    have he : (L.size w:ℝ) ≤ L.size (i::w) := by simp [size_cons]
    have ht := (Nat.cast_le.mpr (L.size_order w) : (L.order w:ℝ) ≤ L.size w).trans he
    calc
      _ = (L.order w:ℝ) * (‖g i‖*M*Real.exp (2*L.degree i)) *
        (‖L.coeff g w‖*M^w.length*Real.exp (2*L.size w)) := by
          rw [coeff,norm_mul,norm_mul,Complex.norm_natCast,List.length_cons,pow_succ,size_cons,
            Nat.cast_add,mul_add,Real.exp_add]
          ring
      _ ≤ (L.size (i::w):ℝ)*H.weight i*((L.size w:ℝ)^w.length*H.weightOf w) := by gcongr; exact hg i
      _ ≤ (L.size (i::w):ℝ)*H.weight i*((L.size (i::w):ℝ)^w.length*H.weightOf w) := by gcongr
      _ = _ := by rw [wcons,List.length_cons,pow_succ]; ring

theorem bounds (hg : H.Fits g) (w : List I) :
    ‖L.coeff g w‖*(M^w.length/w.length.factorial)*(L.size w:ℝ) ≤ H.weightOf w := by
  let N : ℝ := L.size w
  have hn : 0 ≤ N := Nat.cast_nonneg _
  have hh := H.factors hg w
  have hd : 0 < (w.length.factorial:ℝ) := Nat.cast_pos.mpr w.length.factorial_pos
  have hk : N^w.length/w.length.factorial*N ≤ Real.exp (2*N) := by
    rw [two_mul,Real.exp_add]
    exact mul_le_mul (Real.pow_div_factorial_le_exp N hn _) (by linarith [Real.add_one_le_exp N])
      hn (Real.exp_pos _).le
  apply (mul_le_mul_iff_left₀ (Real.exp_pos (2*N))).mp
  calc
    _ = (‖L.coeff g w‖*M^w.length*Real.exp (2*N))*(N/w.length.factorial) := by unfold N; ring
    _ ≤ (N^w.length*H.weightOf w)*(N/w.length.factorial) := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = H.weightOf w * (N^w.length/w.length.factorial*N) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hk (H.wpos w)

lemma bound (hg : H.Fits g) (w : List I) : ‖L.coeff g w‖*(M^w.length/w.length.factorial) ≤ H.weightOf w := by
  have hp := H.mpos
  exact (le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.mpr (L.one_size w))).trans (H.bounds hg w)

end Budget
end Letters
end Hilbert16.Transfer.Cluster


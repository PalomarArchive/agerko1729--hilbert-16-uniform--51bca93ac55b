module

public import Hilbert16.Flags.AdjustedTest

@[expose] public section

/-! Uniform margins and derivative bounds on interpolating
tests. The amplitude and all prescribed jets are bounded,
and the return rate may vary independently. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Gaussian.Adjusted
variable {n : ℕ} {P : Adjusted n} {c J C : ℝ}

structure Bounded (P : Adjusted n) (c J C : ℝ) : Prop where
  accurate : P.precise C
  fixed : P.jetRate = c
  fast : 1 ≤ c
  slow : P.valueRate ∈ Ioc 0 1
  limit : |P.limit| ≤ J
  value : |P.offset| ≤ J
  jets : ‖P.jets‖ ≤ J
  narrow : c * |P.height| ≤ 1

namespace Bounded
variable (h : P.Bounded c J C)
include h

lemma rates : P.valueRate ∈ Icc 0 P.jetRate := ⟨h.slow.1.le,h.slow.2.trans (h.fixed.symm ▸ h.fast)⟩
lemma positive : 0 < c := zero_lt_one.trans_le h.fast
lemma nonneg : 0 ≤ J := (abs_nonneg _).trans h.limit

lemma cost : P.toData.cost ≤ 2*J/c := by
  rw [Data.cost,h.fixed,← mul_div_assoc,← add_div]
  refine div_le_div_of_nonneg_right ?_ h.positive.le
  have ht := (mul_le_of_le_one_right (abs_nonneg P.offset) h.slow.2).trans h.value
  linarith only [ht,h.jets]

lemma data_bound (k : ℕ) : |P.offset| * P.valueRate^k + P.toData.cost * P.jetRate^k ≤ J + (2*J/c)*c^k := by
  rw [h.fixed]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right h.cost (pow_nonneg h.positive.le _))
  exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ h.slow.1.le h.slow.2)).trans h.value

end Bounded

lemma bound_change (n : ℕ) (c J C : ℝ) :
    ∃ M ≥ 0,∀ P : Adjusted n,P.Bounded c J C → ‖P.change‖ ≤ M*|P.height| := by
  obtain ⟨M,hM,hm⟩ := change_bound n
  let T := C+(J+2*J/c*c^(n+3))*M
  refine ⟨max T 0,le_max_right _ _,fun P h => ?_⟩
  have ht := hm P C h.accurate (h.fixed.symm ▸ h.fast) h.rates (h.fixed.symm ▸ h.narrow)
  refine ht.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  exact (add_le_add_right (mul_le_mul_of_nonneg_right (h.data_bound _) hM) C).trans (le_max_left _ _)

theorem bound_jet (n k : ℕ) (c J C : ℝ) :
    ∃ M ≥ 0,∀ P : Adjusted n,P.Bounded c J C → ∀ z : ℂ,|z.im| ≤ 1 → ‖P.line k z‖ ≤ M := by
  obtain ⟨K,hK,hk⟩ := bound_change n c J C
  obtain ⟨M,hM,hm⟩ := Data.jet_bound (n+2) k c
  obtain ⟨N,hN,hn⟩ := amend_bound k (n+1) 1
  let T := (J+2*J/c*c^k)*M + J + K*N
  refine ⟨max T 0,le_max_right _ _,fun P h z hz => le_trans ?_ (le_max_left _ _)⟩
  have hb : ‖P.toData.base k‖ ≤ J := by
    unfold Data.base
    split
    · simpa using h.limit
    simpa using h.nonneg
  have hp : P.jetRate * |z.im| ≤ c := h.fixed.symm ▸ mul_le_of_le_one_right h.positive.le hz
  have ht := hm P.toData z (h.fixed.symm ▸ h.fast) h.rates hp
  have hu := (le_mul_of_one_le_left (abs_nonneg _) h.fast).trans h.narrow
  have he := (hk _ h).trans (mul_le_of_le_one_right hK hu)
  have ha := (hn P.center P.change z hz).trans (mul_le_mul_of_nonneg_right he hN)
  refine (norm_add_le _ _).trans (add_le_add ?_ ha)
  have hs := ht.trans (mul_le_mul_of_nonneg_right (h.data_bound k) hM)
  exact (norm_le_norm_sub_add _ _).trans (add_le_add hs hb)

theorem uniform_margin (n : ℕ) (J C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ c ≥ 1,∃ δ > 0,c*δ ≤ 1 ∧ ∀ P : Adjusted n,P.Bounded c J C → |P.height| ≤ δ →
      ∀ z : ℂ,|z.im| ≤ δ → ∃ t ∈ Icc (0:ℝ) 1,‖P.line 0 z - ↑(P.limit+P.offset*t)‖ ≤ ε := by
  obtain ⟨M,hM,hm⟩ := Data.margin (n+2)
  let c := max 1 (4*J*M/ε)
  have hc : 1 ≤ c := le_max_left _ _
  have hp : 0 < c := zero_lt_one.trans_le hc
  have hs : 2*J/c*M ≤ ε/2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hp]
    have hf := (div_le_iff₀ he).mp (le_max_right 1 (4*J*M/ε))
    change 4*J*M ≤ c*ε at hf
    linarith
  obtain ⟨K,hK,hk⟩ := bound_change n c J C
  obtain ⟨N,hN,hn⟩ := amend_bound 0 (n+1) 1
  let δ := min (1/c) (ε/2/(K*N+1))
  have hd : 0 < δ := by unfold δ;positivity
  have hv : c*δ ≤ 1 := by rw [mul_comm];exact (le_div_iff₀ hp).mp (min_le_left _ _)
  have hq : δ ≤ 1 := (le_mul_of_one_le_left hd.le hc).trans hv
  have ht : K*δ*N ≤ ε/2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < K*N+1)).mp (min_le_right (1/c) (ε/2/(K*N+1)))
    change δ*(K*N+1) ≤ ε/2 at hh
    linarith
  refine ⟨c,hc,δ,hd,hv,fun P h hh z hz => ?_⟩
  have hw : P.jetRate * |z.im| ≤ 1 := by rw [h.fixed];exact (mul_le_mul_of_nonneg_left hz hp.le).trans hv
  obtain ⟨t,hu,hr⟩ := hm P.toData z (h.fixed.symm ▸ hc) h.rates hw
  refine ⟨t,hu,?_⟩
  have ha := (hr.trans (mul_le_mul_of_nonneg_right h.cost hM)).trans hs
  have hb := (hk P h).trans (mul_le_mul_of_nonneg_left hh hK)
  have hd := ((hn P.center P.change z (hz.trans hq)).trans (mul_le_mul_of_nonneg_right hb hN)).trans ht
  rw [line,Pi.add_apply,add_sub_right_comm]
  exact (norm_add_le _ _).trans ((add_le_add ha hd).trans_eq (add_halves ε))

end Hilbert16.Flags.Gaussian.Adjusted

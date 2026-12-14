module

public import Hilbert16.Transfer.Gevrey.JetSum
public import Hilbert16.Transfer.Gevrey.Cauchy

@[expose] public section

/-! Freezing the multiplier, including when the live cutoff takes
integer values. The difference vanishes identically near the base
point for every summand below half the optimal order. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Transfer.Gevrey
variable {E : Type*} [NormedAddCommGroup E] {x : E}
  {s j n m : ℕ} {V : E → ℝ} {A : ℕ → E → ℂ} {v K δ X C H : ℝ}

def freeze (v : ℝ) (A : ℕ → E → ℂ) : E → ℂ := realize (fun _ => v) A

omit [NormedAddCommGroup E] in
lemma freeze_agrees : freeze (V x) A x = realize V A x := rfl

omit [NormedAddCommGroup E] in
lemma freeze_eq (hv : v ≤ n) : freeze v A = fun z => ∑ j ∈ Finset.range n, gate v j * A j z :=
  funext fun _ => truncate_eq hv

lemma freeze_hol [NormedSpace ℂ E] (hv : v ≤ n) (ha : ∀ j < n,AnalyticAt ℂ (A j) x) :
    AnalyticAt ℂ (freeze v A) x := by
  rw [freeze_eq hv]
  exact Finset.analyticAt_fun_sum _ fun j hj => analyticAt_const.mul (ha j (Finset.mem_range.mp hj))

lemma freeze_error (hv : ContinuousAt V x) (hm : (m:ℝ) < V x) (hn : V x < n) :
    realize V A - freeze (V x) A =ᶠ[𝓝 x] fun z => ∑ j ∈ Finset.Ico m n, (gate (V z) j - gate (V x) j) * A j z := by
  filter_upwards [realize_eq (A := A) hv hn,hv.eventually (eventually_gt_nhds hm)] with z hz hm'
  rw [Pi.sub_apply,hz,freeze_eq hn.le,← Finset.sum_sub_distrib]
  simp only [← sub_mul]
  symm
  refine Finset.sum_subset (fun _ hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2) ?_
  intro j hj ht
  have hu : j < m := lt_of_not_ge fun h => ht (Finset.mem_Ico.mpr ⟨h,Finset.mem_range.mp hj⟩)
  have hh : (j:ℝ)+1 ≤ m := by exact_mod_cast hu
  rw [gate_one (hh.trans hm'.le),gate_one (hh.trans hm.le),sub_self,zero_mul]

theorem freeze_jet (s : ℕ) : ∃ B ≥ (1:ℝ), ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {V : E → ℝ} {A : ℕ → E → ℂ} {C K δ X H : ℝ},
    Order K δ X → V x = δ*X → 0 ≤ C → ContDiffAt ℝ s V x → 1 ≤ H →
    (∀ k, 1 ≤ k → k ≤ s → ‖iteratedFDeriv ℝ k V x‖ ≤ H) →
    (∀ j < upper δ X, ContDiffAt ℝ s (A j) x) →
    (∀ j < upper δ X, ∀ k ≤ s, ‖iteratedFDeriv ℝ k (A j) x‖ ≤ H*major C (K/X) j) →
    jetSum s (realize V A) x ≤ B*H^(s+1)*C ∧
    jetSum s (realize V A - freeze (V x) A) x ≤ B*H^(s+1)*C*Real.exp (-(δ/8)*X) := by
  obtain ⟨B,hB,hb⟩ := gated_tail s
  refine ⟨B,hB,?_⟩
  intro E _ _ x V A C K δ X H D he hC hv hH hr ha hA
  have hm := D.left.trans_eq he.symm
  have hn := he.trans_lt D.right
  have hmn : lower δ X ≤ upper δ X := Nat.cast_le.mp (hm.trans hn).le
  constructor
  · rw [jetSum_congr (realize_eq hv.continuousAt hn)]
    have hh := hb (a := fun _ => 0) hC D.nonneg (Nat.zero_le _) D.ratio hv hH hr ha hA (by simp)
    simpa only [Nat.Ico_zero_eq_range,sub_zero,major,pow_zero,Nat.factorial_zero,Nat.cast_one,mul_one] using hh
  rw [jetSum_congr (freeze_error hv.continuousAt hm hn)]
  have hh := hb hC D.nonneg hmn D.ratio hv hH hr ha hA (gate_bound (V x))
  refine hh.trans ?_
  rw [mul_assoc _ C]
  exact mul_le_mul_of_nonneg_left ((geometric hC D.nonneg D.ratio hmn).trans
    (mul_le_mul_of_nonneg_left D.exp hC)) (by positivity)

end Hilbert16.Transfer.Gevrey

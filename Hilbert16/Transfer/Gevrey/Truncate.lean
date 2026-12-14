module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

/-! Smooth finite truncation. The term of index j is turned on
when the cutoff parameter crosses j and is fully included at j+1.
Every local expression therefore has a fixed finite support. -/

noncomputable section

namespace Hilbert16.Transfer.Gevrey

open Set Filter Topology
open Real (smoothTransition)

variable {v : ℝ} {a : ℕ → ℂ} {n m j : ℕ}

def sum (a : ℕ → ℂ) (n : ℕ) := ∑ j ∈ Finset.range n, a j

lemma sum_zero (a : ℕ → ℂ) : sum a 0 = 0 := rfl

lemma sum_succ (a : ℕ → ℂ) (n : ℕ) : sum a (n+1) = sum a n + a n :=
  Finset.sum_range_succ a n

lemma sum_congr {b : ℕ → ℂ} (h : ∀ j < n, a j = b j) : sum a n = sum b n :=
  Finset.sum_congr rfl fun j hj => h j (Finset.mem_range.mp hj)

lemma sum_extend (hm : m ≤ n) (hz : ∀ j, m ≤ j → j < n → a j = 0) : sum a m = sum a n :=
  Finset.sum_subset (Finset.range_mono hm) fun j h hn => hz j
    (le_of_not_gt fun h => hn (Finset.mem_range.mpr h)) (Finset.mem_range.mp h)

def gate (v : ℝ) (j : ℕ) : ℂ := smoothTransition (v-j)

lemma gate_zero (h : v ≤ j) : gate v j = 0 := by
  rw [gate,smoothTransition.zero_of_nonpos (sub_nonpos.mpr h),Complex.ofReal_zero]

lemma gate_one (h : (j:ℝ)+1 ≤ v) : gate v j = 1 := by
  rw [gate,smoothTransition.one_of_one_le (by linarith),Complex.ofReal_one]

lemma gate_bound (v j) : ‖gate v j‖ ≤ 1 := by
  rw [gate,Complex.norm_real,Real.norm_of_nonneg (smoothTransition.nonneg _)]
  exact smoothTransition.le_one _

def enabled (v : ℝ) (a : ℕ → ℂ) (j : ℕ) := gate v j * a j

lemma enabled_bound (v a j) : ‖enabled v a j‖ ≤ ‖a j‖ := by
  rw [enabled,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (gate_bound _ _)

def truncate (v : ℝ) (a : ℕ → ℂ) := sum (enabled v a) ⌈v⌉₊

lemma truncate_eq (hv : v ≤ n) : truncate v a = sum (enabled v a) n := by
  refine sum_extend (Nat.ceil_le.mpr hv) fun j hj _ => ?_
  have hh := (Nat.le_ceil v).trans (Nat.cast_le.mpr hj)
  rw [enabled,gate_zero hh,zero_mul]

lemma prefix_eq (hv : (m:ℝ) ≤ v) : sum (enabled v a) m = sum a m := by
  refine sum_congr fun j hj => ?_
  have hh : (j:ℝ)+1 ≤ m := by exact_mod_cast hj
  rw [enabled,gate_one (hh.trans hv),one_mul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : E → ℝ} {A : ℕ → E → ℂ} {x : E}

def realize (V : E → ℝ) (A : ℕ → E → ℂ) (x : E) := truncate (V x) (fun j => A j x)

omit [NormedSpace ℝ E] in
lemma realize_eq (hv : ContinuousAt V x) (hx : V x < n) :
    realize V A =ᶠ[𝓝 x] fun z => ∑ j ∈ Finset.range n, gate (V z) j * A j z :=
  (hv.eventually (eventually_lt_nhds hx)).mono fun _ hz => truncate_eq hz.le

lemma gate_smooth {N : ℕ∞} (hv : ContDiffAt ℝ N V x) (j) :
    ContDiffAt ℝ N (fun z => gate (V z) j) x :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp x
    (smoothTransition.contDiff.contDiffAt.comp x (hv.sub contDiffAt_const))

lemma smooth {N : ℕ∞} (hv : ContDiffAt ℝ N V x) (hx : V x < n)
    (ha : ∀ j < n, ContDiffAt ℝ N (A j) x) : ContDiffAt ℝ N (realize V A) x :=
  (ContDiffAt.sum fun j hj => (gate_smooth hv j).mul (ha j (Finset.mem_range.mp hj))).congr_of_eventuallyEq
    (realize_eq hv.continuousAt hx)

end Hilbert16.Transfer.Gevrey


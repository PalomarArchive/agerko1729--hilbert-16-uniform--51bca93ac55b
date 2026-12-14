module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-! Pointwise bounds for real jets using local regularity. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Transfer.Gevrey
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {x : E} {n k : ℕ} {A B : ℝ}

theorem jet_comp {f : E → F} {g : F → G} (hf : ContDiffAt ℝ n f x)
    (hg : ContDiffAt ℝ n g (f x)) (hk : k ≤ n)
    (ha : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i f x‖ ≤ A^i)
    (hb : ∀ i ≤ k, ‖iteratedFDeriv ℝ i g (f x)‖ ≤ B) :
    ‖iteratedFDeriv ℝ k (g ∘ f) x‖ ≤ (k.factorial:ℝ)*B*A^k := by
  obtain ⟨D,hD,hd,hy⟩ := eventually_nhds_iff.mp (hg.eventually (by simp))
  obtain ⟨O,hO,ho,hx⟩ := eventually_nhds_iff.mp
    ((hf.eventually (by simp)).and (hf.continuousAt.eventually (hd.mem_nhds hy)))
  have h' : ContDiffOn ℝ n f O := fun z hz => (hO z hz).1.contDiffWithinAt
  have h'' : ContDiffOn ℝ n g D := fun z hz => (hD z hz).contDiffWithinAt
  rw [← iteratedFDerivWithin_of_isOpen k ho hx]
  refine norm_iteratedFDerivWithin_comp_le h'' h' (by exact_mod_cast hk) hd.uniqueDiffOn
    ho.uniqueDiffOn (fun z hz => (hO z hz).2) hx ?_ ?_
  · intro i hi
    rw [iteratedFDerivWithin_of_isOpen i hd hy]
    exact hb i hi
  intro i hi hi'
  rw [iteratedFDerivWithin_of_isOpen i ho hx]
  exact ha i hi hi'

theorem jet_mul {f g : E → ℂ} (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) (hk : k ≤ n)
    (ha : ∀ i ≤ k, ‖iteratedFDeriv ℝ i f x‖ ≤ A) (hb : ∀ i ≤ k, ‖iteratedFDeriv ℝ i g x‖ ≤ B) :
    ‖iteratedFDeriv ℝ k (fun x => f x * g x) x‖ ≤ (2:ℝ)^k * A * B := by
  obtain ⟨O,hO,ho,hx⟩ := eventually_nhds_iff.mp ((hf.eventually (by simp)).and (hg.eventually (by simp)))
  have h' : ContDiffOn ℝ n f O := fun z hz => (hO z hz).1.contDiffWithinAt
  have h'' : ContDiffOn ℝ n g O := fun z hz => (hO z hz).2.contDiffWithinAt
  have hA := (norm_nonneg _).trans (ha k le_rfl)
  have he := norm_iteratedFDerivWithin_mul_le h' h'' ho.uniqueDiffOn hx (n := k) (by exact_mod_cast hk)
  rw [iteratedFDerivWithin_of_isOpen k ho hx] at he
  refine he.trans ?_
  have hh : (2:ℝ)^k = ∑ j ∈ Finset.range (k+1), (k.choose j:ℝ) := by
    exact_mod_cast (Nat.sum_range_choose k).symm
  rw [hh,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [iteratedFDerivWithin_of_isOpen j ho hx,iteratedFDerivWithin_of_isOpen (k-j) ho hx]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (ha _ (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) (by positivity))
    (hb _ (Nat.sub_le _ _)) (norm_nonneg _) (by positivity)

lemma jet_sub_const {f : E → F} (hf : ContDiffAt ℝ n f x) (hk : k ≤ n) (hp : k ≠ 0) (u : F) :
    iteratedFDeriv ℝ k (fun y => f y-u) x = iteratedFDeriv ℝ k f x := by
  change iteratedFDeriv ℝ k (f - (fun _ => u)) x = _
  rw [iteratedFDeriv_sub_apply (i := k) (hf.of_le (by exact_mod_cast hk)) contDiffAt_const,
    iteratedFDeriv_const_of_ne hp,Pi.zero_apply,sub_zero]

end Hilbert16.Transfer.Gevrey

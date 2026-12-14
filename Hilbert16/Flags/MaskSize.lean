module

public import Hilbert16.Flags.MaskDamping
public import Hilbert16.Flags.TwinOperations
public import Hilbert16.Flags.ExponentialJets

@[expose] public section

/-! A single range of intermediate heights tests both the
growth and the cutoff discrepancy for a complete real jet. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Implicit

variable {ι X Y E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {U : ι → ℝ} (hu : Tendsto U l atTop) {a : ℝ} {n k : ℕ}
    {x : ι → X} {g : ι → Y → E} {f : ι → X → Y}

open Reexpansion (read derivative Near Agrees)
open Implicit.Indexed (Budget)
variable {D : Budget l} {q : ι → X → Y}

variable (M : Masks l)
open Reexpansion (compose)

def size (n : ℕ) (f : ι → X → Y) (x : ι → X) (i : ι) :=
  ∑ k ∈ Finset.range (n+1), ‖iteratedFDeriv ℝ k (f i) (x i)‖

theorem maskSize_nonneg (n : ℕ) (f : ι → X → Y) (x : ι → X) (i : ι) : 0 ≤ size n f x i :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem Orders.total (h : Orders l U a n x f) (hv : Tendsto U l atTop) :
    Rate l U a (size n f x) := by
  have ht (s : Finset ℕ) (hs : s ⊆ Finset.range (n+1)) :
      Rate l U a (fun i => ∑ k ∈ s,‖iteratedFDeriv ℝ k (f i) (x i)‖) := by
    induction s using Finset.induction_on with
    | empty => exact Rate.zero (.of_forall fun _ => Finset.sum_empty)
    | insert k s hk ih =>
      simp only [Finset.sum_insert hk]
      apply Rate.add _ (ih (fun j hj => hs (Finset.mem_insert_of_mem hj))) hv
      apply (h.bound k (Nat.le_of_lt_succ (Finset.mem_range.mp (hs (Finset.mem_insert_self ..))))).of_le
      exact .of_forall fun _ => by simp
  exact ht _ fun _ hi => hi

theorem Orders.of_total (hs : ∀ᶠ i in l,ContDiffAt ℝ n (f i) (x i)) (h : Rate l U a (size n f x)) :
    Orders l U a n x f := by
  refine ⟨hs,fun k hk => h.of_le (.of_forall fun i => ?_)⟩
  rw [Real.norm_of_nonneg (maskSize_nonneg n f x i)]
  exact Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j (f i) (x i)‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

theorem Masks.exp_iff : ExpJets l M.V n f x ↔ Orders M.test M.U 0 n (x ∘ Prod.fst) (f ∘ Prod.fst) := by
  constructor
  · exact fun h => ⟨M.fst.eventually h.regular,fun k hk => M.moderate.mpr (h.size k hk)⟩
  exact fun h => ⟨M.projects (P := fun i => ContDiffAt ℝ n (f i) (x i)) h.smooth,
    fun k hk => M.moderate.mp (h.bound k hk)⟩

def Masks.Pair (n : ℕ) (x : ι → X) (f q : ι → X → Y) :=
  ∃ a > 0,Twin (M.budget a) n (x ∘ Prod.fst) (f ∘ Prod.fst) (q ∘ Prod.fst)

theorem Masks.pair_iff : M.Pair n x f q ↔ ExpJets l M.V n f x ∧
    (∀ᶠ i in l,ContDiffAt ℝ n (q i) (x i)) ∧ ∃ r > 0,∀ᶠ i in l,M.Damped i r (size n (f-q) x i) := by
  constructor
  · rintro ⟨a,ha,h⟩
    exact ⟨M.exp_iff.mpr h.live,(M.exp_iff.mpr h.frozen).regular,a/2,half_pos ha,
      M.damped (h.gap.total M.rises) (half_pos ha) (half_lt_self ha)⟩
  rintro ⟨hf,hq,r,hr,he⟩
  have ha := M.rate hr.le (.of_forall (maskSize_nonneg n (f-q) x)) he
  refine ⟨r,hr,Twin.of_gap hr.le (M.exp_iff.mp hf) (Orders.of_total ?_ ha)⟩
  exact M.fst.eventually ((hf.regular.and hq).mono fun _ hh => hh.1.sub hh.2)


end Hilbert16.Flags.Response

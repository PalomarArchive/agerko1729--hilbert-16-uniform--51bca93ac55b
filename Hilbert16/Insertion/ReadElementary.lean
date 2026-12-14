module

public import Hilbert16.Insertion.ReadOps
public import Hilbert16.Insertion.Words
public import Hilbert16.Insertion.LinearBounded

@[expose] public section

/-! Transfer tests for compact analytic arguments and exponentials. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Bridge
open Elimination Insertion Flags
variable {X : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {n : ℕ} {z : ℕ → Fin n → ℝ} {C : Flagged z} {R : Rings}

variable {a : Atom}

theorem Atom.bounded_channels (q : (Fin n → ℝ) →L[ℝ] a.A.X)
    (h : ∀ᶠ i in atTop, q (z (C.σ i)) ∈ a.box) {M : ℝ} (hb : ∀ᶠ i in atTop, ‖q (z (C.σ i))‖ ≤ M)
    (l : List a.A.X) : Reads C (directions a.f l ∘ q ∘ C.back) R := by
  obtain ⟨A,c,hA⟩ := linear_bounded C q hb
  have ht : Tendsto (fun i => q (z (C.σ i))) atTop (𝓝 (A C.box.b + c)) := by
    refine (((A.continuous.tendsto _).comp C.box.hy).add_const c).congr' ?_
    filter_upwards [C.domain] with i hi
    exact (hA (C.box.atHit i)).symm.trans (congrArg q (C.back_coords hi))
  have ha := a.extension _ (isClosed_closure.mem_of_tendsto ht (h.mono fun _ hi => subset_closure hi))
  intro p
  have hv : AnalyticAt ℝ (fun y => p (directions a.f l (A y + c))) C.box.b :=
    (p.analyticAt _).comp ((analytic_directions ha l).comp (f := fun y => A y + c) ((A.analyticAt _).add analyticAt_const))
  refine (reads.of_regular (R := R) (C.weights.regular_ordinary hv)).congr (Eventually.of_forall fun x => ?_)
  exact congrArg (p ∘ directions a.f l) (hA x).symm

theorem Atom.compact_channels (h : IsCompact (closure a.box)) : a.Channels R := by
  intro n z C q hi l
  obtain ⟨M,hM⟩ := h.exists_bound_of_continuousOn (continuous_id.continuousOn)
  exact a.bounded_channels q hi (hi.mono fun _ hx => hM _ (subset_closure hx)) l

theorem Atom.exponential_channels : Atom.exponential.Channels R := by
  intro n z C q _ l p
  have he := C.weights.regular_exp (linear_form C q)
  refine (reads.of_regular (R := R) (he.smul (p l.prod))).congr (Eventually.of_forall fun x => ?_)
  change p l.prod * Real.exp (q (C.back x)) = p (directions Real.exp l (q (C.back x)))
  rw [directions_exp,mul_comm l.prod,← smul_eq_mul (Real.exp _),map_smul,smul_eq_mul,mul_comm]

theorem back_reads (C : Flagged z) : Reads C C.back R := by
  intro p
  have h (i : Fin n) := reads.of_regular (R := R) ((C.regular_coord i).smul (p (Pi.single i 1)))
  refine (reads.sum Finset.univ h).congr (Eventually.of_forall fun x => ?_)
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,comp_apply]
  nth_rw 2 [← Complexify.sum_basis (C.back x)]
  simp only [map_sum,map_smul,smul_eq_mul,mul_comm]
  congr!

end Hilbert16.Interior.Bridge

module

public import Hilbert16.Flags.HeadGenerators

@[expose] public section

/-! Finite truncations with a strict lexicographic gap. -/

noncomputable section
open Function Set Filter Metric Topology
open scoped Classical
namespace Hilbert16.Flags.Generated
variable {K E P I α : Type*} [RCLike K] [NormedAddCommGroup E] [NormedSpace K E]
  [Fintype P] [Fintype I] {n : ℕ} {b : E} {F : P → Space E I K → K}

theorem partial_sum {V : Type*} (s : Finset V) (f : V → K) :
    HasSum (fun u => if u ∈ s then f u else 0) (∑ u ∈ s, f u) := by
  have h : HasSum (fun u => if u ∈ s then f u else 0) (∑ u ∈ s, if u ∈ s then f u else 0) :=
    hasSum_sum_of_ne_finset_zero fun u hu => ite_eq_right hu
  simpa using h

theorem shifted_character (χ : Character n α K) (a e : Exponent n) (t : α) :
    χ (.ofAdd (-a)) t * χ (.ofAdd e) t = χ (.ofAdd (e-a)) t := by
  rw [sub_eq_add_neg,add_comm]
  exact (congrFun (map_mul χ (.ofAdd (-a)) (.ofAdd e)) t).symm

namespace Expansion
variable (T : Expansion b F) (A : Generators n P I) (χ : Character n α K)
  (s : Finset (P × List I))

def accepted (y : E) (t : α) := ∑ u ∈ s, χ (.ofAdd (A.index u)) t * T.raw u y

def rejected (a : Exponent n) (y : E) (t : α) (u : P × List I) :=
  if u ∈ s then 0 else χ (.ofAdd (A.index u-a)) t * T.raw u y

theorem subtract_cut {t : α} {y : E} (hy : y ∈ ball b T.radius) (ht : ‖A.inputs χ t‖ ≤ T.radius)
    (a : Exponent n) :
    HasSum (T.rejected A χ s a y t)
      (χ (.ofAdd (-a)) t * (A.read χ F y t - T.accepted A χ s y t)) := by
  have he := (T.sums A χ hy ht).sub (partial_sum s fun u => χ (.ofAdd (A.index u)) t * T.raw u y)
  refine (he.mul_left _).congr_fun fun u => ?_
  by_cases h : u ∈ s
  · simp [rejected,h]
  simp only [rejected,ite_eq_right h,sub_zero,← mul_assoc,shifted_character]

theorem cut_limit {l : Filter α} {ord : α → E} {y : E} {a : Exponent n}
    (hχ : ∀ e, 0 < e → Tendsto (χ (.ofAdd e)) l (𝓝 0))
    (hy : y ∈ ball b T.radius) (ho : Tendsto ord l (𝓝 y)) (ha : ∀ u ∉ s, a < A.index u) :
    Tendsto (fun t => χ (.ofAdd (-a)) t * (A.read χ F (ord t) t - T.accepted A χ s (ord t) t))
      l (𝓝 0) := by
  have hout := ho.eventually (isOpen_ball.mem_nhds hy)
  have he (u) : Tendsto (fun t => T.rejected A χ s a (ord t) t u) l (𝓝 0) := by
    by_cases h : u ∈ s
    · simpa [rejected,h] using (tendsto_const_nhds (x := (0:K)) (f := l))
    have hh := (hχ _ (sub_pos.mpr (ha u h))).mul ((T.raw_analytic u _ hy).continuousAt.tendsto.comp ho)
    simpa [rejected,h,comp_def] using hh
  have hb : ∀ᶠ t in l, ∀ u, ‖T.rejected A χ s a (ord t) t u‖ ≤ T.bound u := by
    filter_upwards [hout,A.uniform_tail χ hχ a T.pos] with t ht hu u
    by_cases h : u ∈ s
    · simpa [rejected,h] using T.nonneg u
    rw [rejected,ite_eq_right h,norm_mul,mul_comm]
    exact (mul_le_mul_of_nonneg_left (hu u (ha u h)) (norm_nonneg _)).trans (T.majorant ht u)
  have hh := tendsto_tsum_of_dominated_convergence T.summable he hb
  rw [tsum_zero] at hh
  apply hh.congr'
  filter_upwards [hout,(tendsto_zero_iff_norm_tendsto_zero.mp (A.inputs_small χ hχ)).eventually
    (eventually_le_nhds T.pos)] with t ht hv
  exact (T.subtract_cut A χ s ht hv a).tsum_eq

end Expansion
end Hilbert16.Flags.Generated

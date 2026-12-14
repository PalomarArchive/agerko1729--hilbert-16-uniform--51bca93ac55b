module

public import Hilbert16.Flags.WordCut

@[expose] public section

/-!
# Parentwise finite transitions for convergent combinations

Each coefficient is a convergent expression over the slower
scales. The coefficient functions do not depend on the cutoff
or on the evaluation filter. The normalized remainder tends
to zero for any tail exponents at the last retained level.
-/

noncomputable section
open Function Set Filter Metric Topology
open scoped Classical
namespace Hilbert16.Flags.Generated
open Exponent
variable {K E P I α : Type*} [RCLike K] [NormedAddCommGroup E] [NormedSpace K E]
  [Fintype P] [Fintype I] {n : ℕ} {b : E} {F : P → Space E I K → K}

namespace Generators
variable (A : Generators (n+1) P I)

def initial (r : ℝ) := (A.cut r).biUnion A.pieces

@[simp] theorem mem_initial {u : P × List A.Active} {r : ℝ} :
    u ∈ A.initial r ↔ A.level u ≤ r := by
  simp [initial]

theorem disjoint_pieces (r : ℝ) : (↑(A.cut r) : Set ℝ).PairwiseDisjoint A.pieces := by
  intro h _ k _ hk
  exact Finset.disjoint_left.mpr fun _ hu hv => hk ((A.mem_pieces.mp hu).symm.trans (A.mem_pieces.mp hv))

def mixed (F : P → Space E I K → K) (p : P) := F p ∘ A.flatten

omit [Fintype P] in
theorem mixed_analytic (hf : ∀ p, AnalyticAt K (F p) (b,0)) (p : P) :
    AnalyticAt K (A.mixed F p) ((b,0),0) := by
  apply (hf p).comp_of_eq (A.analytic_flatten _)
  ext <;> simp [flatten]

omit [Fintype I] [NormedAddCommGroup E] [NormedSpace K E] in
theorem mixed_read (χ : Character (n+1) α K) (y : E) (t : α) :
    A.front.read χ (A.mixed F) (y,A.idle χ t) t = A.read χ F y t := by
  simp only [read,mixed,comp_apply,flatten_inputs]
  rfl

end Generators

structure HeadExpansion (A : Generators (n+1) P I) (b : E) (F : P → Space E I K → K) where
  terms : Expansion (b,0) (A.mixed F)

theorem exists_headExpansion (A : Generators (n+1) P I) (hf : ∀ p, AnalyticAt K (F p) (b,0)) :
    Nonempty (HeadExpansion A b F) :=
  ⟨⟨(exists_expansion (A.mixed_analytic hf)).some⟩⟩

namespace HeadExpansion
variable {A : Generators (n+1) P I} (H : HeadExpansion A b F)

def fn (h : ℝ) (u : ↥(A.pieces h)) := H.terms.raw u.val

theorem analytic (h : ℝ) (u : ↥(A.pieces h)) : AnalyticAt K (H.fn h u) (b,0) :=
  H.terms.raw_analytic _ _ (mem_ball_self H.terms.pos)

def child (h : ℝ) (χ : Character n α K) (y : E) (t : α) :=
  (A.child h).read χ (H.fn h) y t

variable (χ : Character (n+1) α K)

def term (h : ℝ) (y : E) (t : α) :=
  χ (.ofAdd (cons h 0)) t * H.child h (remaining χ) y t

def truncate (r : ℝ) (y : E) (t : α) := ∑ h ∈ A.cut r, H.term χ h y t

theorem term_eq (h : ℝ) (y : E) (t : α) :
    H.term χ h y t = H.terms.accepted A.front χ (A.pieces h) (y,A.idle χ t) t := by
  simp only [term,child,Generators.read,Generators.child_inputs,Finset.mul_sum,Expansion.accepted]
  rw [← Finset.sum_coe_sort (A.pieces h) (fun u => χ (.ofAdd (A.front.index u)) t *
    H.terms.raw u (y,A.idle χ t))]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  have he : head (A.front.index u.val) = h := A.mem_pieces.mp u.2
  rw [split_character χ (A.front.index u.val),Pi.mul_apply,he,mul_assoc]
  rfl

theorem truncate_eq (r : ℝ) (y : E) (t : α) :
    H.truncate χ r y t = H.terms.accepted A.front χ (A.initial r) (y,A.idle χ t) t := by
  simp only [truncate,term_eq,Expansion.accepted,Generators.initial,Finset.sum_biUnion (A.disjoint_pieces r)]

theorem sums {y : E} {t : α} (hy : (y,A.idle χ t) ∈ ball (b,0) H.terms.radius)
    (ht : ‖A.front.inputs χ t‖ ≤ H.terms.radius) :
    HasSum (fun h => H.term χ h y t) (A.read χ F y t) := by
  have hs := (H.terms.sums A.front χ hy ht).tsum_fiberwise A.level
  rw [A.mixed_read] at hs
  refine hs.congr_fun fun h => ?_
  have he : A.level ⁻¹' {h} = ↑(A.pieces h) := by ext; simp
  rw [he,term_eq]
  exact (Finset.tsum_subtype _ _).symm

variable {l : Filter α} {ord : α → E} {y : E}

theorem transition (hχ : ∀ a, 0 < a → Tendsto (χ (.ofAdd a)) l (𝓝 0))
    (hy : y ∈ ball b H.terms.radius) (ho : Tendsto ord l (𝓝 y))
    (r : ℝ) (e : Exponent (n+1)) (he : head e ≤ r) :
    Tendsto (fun t => χ (.ofAdd (-e)) t * (A.read χ F (ord t) t - H.truncate χ r (ord t) t))
      l (𝓝 0) := by
  have hp : (y,(0 : A.Dormant → K)) ∈ ball (b,0) H.terms.radius := by
    simpa [mem_ball,Prod.dist_eq] using hy
  have hm : Tendsto (A.idle χ) l (𝓝 0) := tendsto_pi_nhds.mpr fun i => hχ _ (A.pos i)
  have hu (u) (h : u ∉ A.initial r) : e < A.front.index u :=
    lt_iff.mpr (.inl (he.trans_lt (lt_of_not_ge (fun h' => h (A.mem_initial.mpr h')))))
  simpa only [Generators.mixed_read,truncate_eq] using
    H.terms.cut_limit A.front χ (A.initial r) hχ hp (ho.prodMk_nhds hm) hu

end HeadExpansion
end Hilbert16.Flags.Generated

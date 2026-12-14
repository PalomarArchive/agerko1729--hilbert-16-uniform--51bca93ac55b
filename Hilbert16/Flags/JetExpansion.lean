module

public import Hilbert16.Flags.JetWords
public import Hilbert16.Flags.HeadExpansion

@[expose] public section

/-!
# Common coefficient functions on the full ordinary domain

All choices of local convergence radii use the same coefficient
functions. At every point where the original expressions are
analytic the child expressions are analytic, and the finite
transition applies to arbitrary converging ordinary parameters.
-/

noncomputable section
open Set Function Filter Metric Topology
open scoped Classical
namespace Hilbert16.Flags.Generated
open Exponent
variable {K E P I α : Type*} [RCLike K] [NormedAddCommGroup E] [NormedSpace K E]
  [Fintype P] [Fintype I] {b : E} {F : P → Space E I K → K} {n : ℕ}

theorem exists_jetExpansion [DecidableEq I] (hf : ∀ p, AnalyticAt K (F p) (b,0)) :
    ∃ T : Expansion b F, ∀ u, T.raw u = jetWord (F u.1) u.2 := by
  choose T hT using fun p => exists_jetWords (hf p)
  have h : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ p : P, δ ≤ (T p).radius ∧ δ ≤ (T p).span :=
    eventually_all.mpr fun p =>
      ((eventually_le_nhds (T p).radius_pos).and (eventually_le_nhds (T p).span_pos)).filter_mono
        nhdsWithin_le_nhds
  obtain ⟨δ,hδ,hb⟩ := (eventually_mem_nhdsWithin.and h).exists
  exact ⟨⟨T,δ,hδ,fun p => (hb p).1,fun p => (hb p).2⟩,fun u => congrFun (hT u.1) u.2⟩

namespace Generators
variable (A : Generators (n+1) P I)

def fn (F : P → Space E I K → K) (h : ℝ) (u : ↥(A.pieces h)) :=
  jetWord (A.mixed F u.val.1) u.val.2

theorem fn_analytic (hf : ∀ p, AnalyticAt K (F p) (b,0)) (h : ℝ) (u : ↥(A.pieces h)) :
    AnalyticAt K (A.fn F h u) (b,0) :=
  analytic_jetTuple _ _ (A.mixed_analytic hf _)

theorem exists_jetHead (hf : ∀ p, AnalyticAt K (F p) (b,0)) :
    ∃ H : HeadExpansion A b F, H.fn = A.fn F := by
  obtain ⟨T,hT⟩ := exists_jetExpansion (A.mixed_analytic hf)
  refine ⟨⟨T⟩,funext fun h => funext fun u => ?_⟩
  simpa only [fn,HeadExpansion.fn] using hT u.val

def term (χ : Character (n+1) α K) (F : P → Space E I K → K) (h : ℝ) (y : E) (t : α) :=
  χ (.ofAdd (cons h 0)) t * (A.child h).read (remaining χ) (A.fn F h) y t

def truncate (χ : Character (n+1) α K) (F : P → Space E I K → K) (r : ℝ) (y : E) (t : α) :=
  ∑ h ∈ A.cut r, A.term χ F h y t

theorem transition (χ : Character (n+1) α K) {l : Filter α} {ord : α → E}
    (hχ : ∀ a, 0 < a → Tendsto (χ (.ofAdd a)) l (𝓝 0))
    (hf : ∀ p, AnalyticAt K (F p) (b,0)) (ho : Tendsto ord l (𝓝 b))
    (r : ℝ) (e : Exponent (n+1)) (he : head e ≤ r) :
    Tendsto (fun t => χ (.ofAdd (-e)) t * (A.read χ F (ord t) t - A.truncate χ F r (ord t) t))
      l (𝓝 0) := by
  obtain ⟨H,hH⟩ := A.exists_jetHead hf
  simpa only [truncate,term,HeadExpansion.truncate,HeadExpansion.term,HeadExpansion.child,hH] using
    H.transition χ hχ (mem_ball_self H.terms.pos) ho r e he

end Generators
end Hilbert16.Flags.Generated

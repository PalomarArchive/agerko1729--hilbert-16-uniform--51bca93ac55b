module

public import Hilbert16.Flags.WordSeries
public import Mathlib.Analysis.Analytic.Uniqueness

@[expose] public section

/-!
# Grouping convergent flag coefficients

All words for a given exponent are kept until their coefficient
functions are added. The identity theorem on a common ball
allows any number of zero germs to be dropped simultaneously.
-/

noncomputable section
open Set Filter Function Metric Topology
namespace Hilbert16.Flags.Generated
variable {K E P I α : Type*} [RCLike K] [NormedAddCommGroup E] [NormedSpace K E]
  [Fintype P] [Fintype I] [DecidableEq I] {n : ℕ}

structure Expansion (b : E) (F : P → Space E I K → K) where
  series : ∀ p, WordExpansion b (F p)
  radius : ℝ
  pos : 0 < radius
  ordinary : ∀ p, radius ≤ (series p).radius
  input : ∀ p, radius ≤ (series p).span

variable {b : E} {F : P → Space E I K → K}

theorem exists_expansion (hf : ∀ p, AnalyticAt K (F p) (b,0)) : Nonempty (Expansion b F) := by
  let T := fun p => (exists_wordExpansion b (hf p)).some
  have h : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ p : P, δ ≤ (T p).radius ∧ δ ≤ (T p).span :=
    eventually_all.mpr fun p =>
      ((eventually_le_nhds (T p).radius_pos).and (eventually_le_nhds (T p).span_pos)).filter_mono
        nhdsWithin_le_nhds
  obtain ⟨δ,hδ,hb⟩ := (eventually_mem_nhdsWithin.and h).exists
  exact ⟨⟨T,δ,hδ,fun p => (hb p).1,fun p => (hb p).2⟩⟩

namespace Generators
variable (A : Generators n P I) (χ : Multiplicative (Exponent n) →* (α → K))

def inputs (t : α) : I → K := fun j => χ (.ofAdd (A.step j)) t
def read (F : P → Space E I K → K) (y : E) (t : α) :=
  ∑ p, χ (.ofAdd (A.shift p)) t * F p (y,A.inputs χ t)

omit [Fintype P] [Fintype I] [DecidableEq I] in
theorem inputs_small {l : Filter α} (hχ : ∀ a, 0 < a → Tendsto (χ (.ofAdd a)) l (𝓝 0)) :
    Tendsto (A.inputs χ) l (𝓝 0) := tendsto_pi_nhds.mpr fun i => hχ _ (A.pos i)

omit [Fintype P] [Fintype I] [DecidableEq I] in
theorem monomial_eq (p : P) (w : List I) (t : α) :
    χ (.ofAdd (A.index (p,w))) t = χ (.ofAdd (A.shift p)) t * (w.map (A.inputs χ t)).prod := by
  change χ (.ofAdd (A.shift p) * .ofAdd (A.advance w)) t = _
  rw [map_mul,Pi.mul_apply,character_advance]
  rfl

omit [DecidableEq I] in
theorem group {f : P × List I → K} {c : K} (h : HasSum f c) :
    HasSum (fun a => ∑ u ∈ A.terms a, f u) c := by
  refine (h.tsum_fiberwise A.index).congr_fun (fun a => ?_)
  have he : A.index ⁻¹' {a} = ↑(A.terms a) := by ext; simp
  rw [he]
  exact (Finset.tsum_subtype (A.terms a) f).symm

end Generators

namespace Expansion
variable (T : Expansion b F) (A : Generators n P I)

def raw (u : P × List I) := (T.series u.1).coeff u.2
def bound (u : P × List I) := (T.series u.1).bound u.2
def coeff (a : Exponent n) := ∑ u ∈ A.terms a, T.raw u

omit [Fintype P] [DecidableEq I] in
theorem raw_analytic (u : P × List I) : AnalyticOnNhd K (T.raw u) (ball b T.radius) :=
  ((T.series _).analytic _).mono (ball_subset_ball (T.ordinary _))

omit [DecidableEq I] in
theorem analytic (a : Exponent n) : AnalyticOnNhd K (T.coeff A a) (ball b T.radius) :=
  fun y hy => Finset.analyticAt_sum _ (fun u _ => T.raw_analytic u y hy)

omit [DecidableEq I] in
theorem center (a : Exponent n) : AnalyticAt K (T.coeff A a) b :=
  T.analytic A a b (mem_ball_self T.pos)

def array : Series n (AnalyticGerm K K b) :=
  Series.ofCoeff (fun a => AnalyticGerm.of (T.coeff A a) (T.center A a)) (A.tree.mono (by
    intro a ha
    by_contra h
    have he : A.terms a = ∅ := by
      ext u
      simpa using (show A.index u ≠ a from fun he => h ⟨u,he⟩)
    apply ha
    apply (AnalyticGerm.of_eq_zero _).mpr
    simp [coeff,he]))

omit [DecidableEq I] in
theorem zero_on [NormedSpace ℝ E] {a : Exponent n} (h : (T.array A).coeff a = 0) :
    EqOn (T.coeff A a) 0 (ball b T.radius) :=
  (T.analytic A a).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball _ _).isPreconnected (mem_ball_self T.pos)
      ((AnalyticGerm.of_eq_zero (T.center A a)).mp h)

omit [Fintype P] [DecidableEq I] in
theorem majorant {y : E} (hy : y ∈ ball b T.radius) (u : P × List I) :
    ‖T.raw u y‖ * T.radius^u.2.length ≤ T.bound u :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ T.pos.le (T.input u.1) _) (norm_nonneg _)).trans
    ((T.series u.1).majorant _ (ball_subset_ball (T.ordinary u.1) hy) u.2)

omit [Fintype P] [DecidableEq I] in
theorem nonneg (u : P × List I) : 0 ≤ T.bound u :=
  (mul_nonneg (norm_nonneg _) (pow_nonneg T.pos.le _)).trans (T.majorant (mem_ball_self T.pos) u)

omit [DecidableEq I] in
theorem summable : Summable T.bound :=
  (summable_prod_of_nonneg T.nonneg).mpr ⟨fun p => (T.series p).summable,Summable.of_finite⟩

variable (χ : Multiplicative (Exponent n) →* (α → K))

omit [DecidableEq I] in
theorem sums {t : α} {y : E} (hy : y ∈ ball b T.radius) (ht : ‖A.inputs χ t‖ ≤ T.radius) :
    HasSum (fun u => χ (.ofAdd (A.index u)) t * T.raw u y) (A.read χ F y t) := by
  let f := fun u => χ (.ofAdd (A.index u)) t * T.raw u y
  have hs : Summable f := by
    let B := fun u : P × List I => ‖χ (.ofAdd (A.shift u.1)) t‖ * T.bound u
    have hB : 0 ≤ B := fun u => mul_nonneg (norm_nonneg _) (T.nonneg u)
    have hx : Summable B := (summable_prod_of_nonneg hB).mpr
      ⟨fun p => (T.series p).summable.mul_left ‖χ (.ofAdd (A.shift p)) t‖,Summable.of_finite⟩
    apply hx.of_norm_bounded
    intro u
    change ‖χ (.ofAdd (A.shift u.1) * .ofAdd (A.advance u.2)) t * T.raw u y‖ ≤
      ‖χ (.ofAdd (A.shift u.1)) t‖ * T.bound u
    rw [map_mul,Pi.mul_apply,norm_mul,norm_mul,mul_assoc,mul_comm _ ‖T.raw u y‖]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have hv := A.advance_le χ (fun i => (norm_le_pi_norm (A.inputs χ t) i).trans ht) u.2
    exact (mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans (T.majorant hy u)
  have hf (p : P) : HasSum (fun w => f (p,w))
      (χ (.ofAdd (A.shift p)) t * F p (y,A.inputs χ t)) := by
    have hh := (T.series p).sums y (ball_subset_ball (T.ordinary p) hy) _ (ht.trans (T.input p))
    refine (hh.mul_left _).congr_fun fun w => ?_
    simp only [f,A.monomial_eq,raw]
    ring
  have he := (hs.hasSum.prod_fiberwise hf).unique (hasSum_fintype _)
  change (∑' u, f u) = A.read χ F y t at he
  rw [← he]
  exact hs.hasSum

omit [DecidableEq I] in
theorem grouped {t : α} {y : E} (hy : y ∈ ball b T.radius) (ht : ‖A.inputs χ t‖ ≤ T.radius) :
    HasSum (fun a => χ (.ofAdd a) t * T.coeff A a y) (A.read χ F y t) := by
  apply (A.group (T.sums A χ hy ht)).congr_fun
  intro a
  rw [coeff,Finset.sum_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun u hu => by rw [A.mem_terms.mp hu])

end Expansion
end Hilbert16.Flags.Generated

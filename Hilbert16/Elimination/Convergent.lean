module

public import Hilbert16.Elimination.ExpLayout
public import Hilbert16.Flags.Regular

@[expose] public section

/-!
# Exact elimination for convergent monomial expressions

All lexicographically positive monomials can be independent
arguments of an ordinary analytic function. Introduce their
graphs and use Proposition 3.23. This gives the exact conclusion
directly for this class on every saturated initial chart.
-/

noncomputable section
open Set Function Filter Topology
namespace Hilbert16.Elimination
open Flags Flags.Generated
namespace Scales

variable {B : Box} {n : ℕ} (D : Scales B n)
  {P I : Type} [Fintype P] [Fintype I] (A : Generators n P I) (F : P → Space B.Y I ℝ → ℝ)

namespace Presentation

abbrev E (B : Box) (I : Type) := (B.X × B.Y) × (I → ℝ)

def args : E B I →L[ℝ] Space B.Y I ℝ :=
  ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    (ContinuousLinearMap.snd ℝ _ _)

def data (z : Space B.Y I ℝ) := fun p => F p z
def graph (q : B.X × B.Y) : E B I := (q,A.inputs D.character q)

def main (q : E B I) := ∑ p, D.monomial (A.shift p) q.1 * F p (args q)
def side (i : I) (q : E B I) := q.2 i - D.monomial (A.step i) q.1
def system (q : E B I) := (main D A F q)^2 + ∑ i, (side D A i q)^2

theorem expr (hd : D.Exponential) : ExpExpr (data F ∘ args) (system D A F) := by
  let H := data F ∘ args
  let L := ContinuousLinearMap.fst ℝ (B.X × B.Y) (I → ℝ)
  have ht (p : P) : ExpExpr H (fun q : E B I => D.monomial (A.shift p) q.1 * F p (args q)) :=
    ((hd.mono (A.shift p)).pullZero L H).mul (ExpExpr.leaf (h := H) (ContinuousLinearMap.proj p))
  have hu (i : I) : ExpExpr H (side D A i) :=
    (ExpExpr.input ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _))).sub
      ((hd.mono (A.step i)).pullZero L H)
  have hm : ExpExpr H (main D A F) := by
    rw [show main D A F = ∑ p, fun q => D.monomial (A.shift p) q.1 * F p (args q) by
      ext q; rw [Finset.sum_apply]; rfl]
    exact ExpExpr.sum _ fun p _ => ht p
  rw [show system D A F = main D A F ^ 2 + ∑ i, side D A i ^ 2 by
    ext q; simp only [Pi.add_apply,Pi.pow_apply,Finset.sum_apply,system]]
  exact hm.square.add (ExpExpr.sum _ fun i _ => (hu i).square)

theorem zeros (q : E B I) : system D A F q = 0 ↔ D.generated A F q.1 = 0 ∧ q = graph D A q.1 := by
  have h (i : I) (_ : i ∈ Finset.univ) := sq_nonneg (side D A i q)
  rw [system,add_eq_zero_iff_of_nonneg (sq_nonneg _) (Finset.sum_nonneg h),
    Finset.sum_eq_zero_iff_of_nonneg h]
  simp only [sq_eq_zero_iff,Finset.mem_univ,true_implies,side,sub_eq_zero]
  have he : (∀ i, q.2 i = D.monomial (A.step i) q.1) ↔ q = graph D A q.1 :=
    ⟨fun hi => Prod.ext rfl (funext hi),fun hh i => congrFun (congrArg Prod.snd hh) i⟩
  rw [he]
  refine and_congr_left fun hh => ?_
  rw [hh]
  rfl

theorem isolated {q : B.X × B.Y} (h : q ∈ isolatedZeros (D.generated A F)) :
    graph D A q ∈ isolatedZeros (system D A F) := by
  refine Continuation.lift_isolated continuousAt_fst ((zeros D A F _).mpr ⟨h.1,rfl⟩) ?_ h
  refine Eventually.of_forall fun z hz => ?_
  obtain ⟨hz,he⟩ := (zeros D A F z).mp hz
  exact ⟨hz,fun hh => he.trans (congrArg (graph D A) hh)⟩

omit [Fintype P] [Fintype I] in
theorem limit : Tendsto (args ∘ graph D A ∘ B.atHit) atTop (𝓝 (B.b,0)) :=
  B.hy.prodMk_nhds ((A.inputs_small D.character (fun _ h => D.small h B.b)).comp B.hits)

end Presentation
open Presentation

/-- There are only finitely many possible late isolated hits
even with arbitrarily large signed monomial prefactors. -/
theorem finite_generated (hd : D.Exponential) (hF : ∀ p, AnalyticAt ℝ (F p) (B.b,0))
    (hi : B.Isolated (D.generated A F)) :
    ∃ K : Set (B.X × B.Y), K.Finite ∧ ∀ᶠ i in atTop, B.atHit i ∈ K := by
  have ha : AnalyticAt ℝ (data F) (B.b,0) := AnalyticAt.pi hF
  obtain ⟨V,hV,hk⟩ := (expr D A F hd).structural.finite_near (π := Presentation.args)
    isOpen_univ (JetPoly.leaf Jet.base).rational ha
  refine ⟨_,hk.image Prod.fst,?_⟩
  filter_upwards [hi,(limit D A).eventually hV] with i hi hV
  exact ⟨graph D A (B.atHit i),⟨⟨mem_univ _,hV⟩,isolated D A F hi⟩,rfl⟩

theorem exact_regular {D : Scales B n} {f : B.Scalar} (hd : D.Exponential) (hn : 0 < n)
    (hf : D.Regular f) : ¬ B.Isolated f := by
  intro hi
  obtain ⟨P,I,_,_,A,F,hF,h⟩ := hf
  have he : B.SameZeros f (D.generated A F) := by
    filter_upwards [B.hits.eventually (eventually_bind.mp h)] with i hi
    exact hi.mono fun _ he => by rw [he]
  obtain ⟨K,hK,ht⟩ := finite_generated D A F hd hF (hi.transfer he)
  let u := D.Z ⟨0,hn⟩
  obtain ⟨M,hM⟩ := (hK.image u).bddAbove
  obtain ⟨i,hi,hu⟩ := (ht.and (((D.grows B.b ⟨0,hn⟩).comp B.hits).eventually_gt_atTop M)).exists
  exact hu.not_ge (hM (mem_image_of_mem _ hi))

end Scales

theorem Flagged.exact_regular {ι : Type} [Fintype ι] {a : ℕ → ι → ℝ} (C : Flagged a)
    {f : C.box.Scalar} (hf : C.weights.Regular f) : ¬ C.box.Isolated f :=
  Scales.exact_regular C.exponential (Nat.zero_lt_succ _) hf

end Hilbert16.Elimination

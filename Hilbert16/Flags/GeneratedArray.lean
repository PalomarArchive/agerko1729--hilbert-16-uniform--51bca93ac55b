module

public import Hilbert16.Flags.PlaceExpansion
public import Hilbert16.Flags.TestCharacter
public import Hilbert16.Flags.JetExpansion

@[expose] public section

/-!
# Compatibility of the analytic transitions with the full coefficient array

Expanding one parent at a time and grouping all words at
once give the same array of analytic germs. The proof uses
the uniqueness of coefficients along a separating test ray.
-/

noncomputable section
open Filter Function Set Metric Topology
open scoped Classical
namespace Hilbert16.Flags.Generated
open Exponent
variable {n : ℕ} {E K P I : Type*} [RCLike K] [NormedAddCommGroup E] [NormedSpace K E]
  [Fintype P] [Fintype I] {b : E} {F : P → Space E I K → K}

def Generators.array (A : Generators n P I) (hf : ∀ p, AnalyticAt K (F p) (b,0)) : Array n K b :=
  (exists_expansion hf).some.array A

variable [NormedSpace ℝ E]

theorem Generators.array_eq (A : Generators n P I) (hf : ∀ p, AnalyticAt K (F p) (b,0))
    (T : Expansion b F) : A.array hf = T.array A := Expansion.independent _ _ _

namespace HeadExpansion
variable {A : Generators (n+1) P I} (H : HeadExpansion A b F)

def expansion (h : ℝ) : Expansion b (H.fn h) := (exists_expansion (H.analytic h)).some

def placed (h : ℝ) := (H.expansion h).array ((A.child h).place h)

omit [NormedSpace ℝ E] in
theorem placed_sum (h : ℝ) (a : Exponent n) :
    (∑ k ∈ A.cut h, H.placed k).coeff (cons h a) = ((H.expansion h).array (A.child h)).coeff a := by
  rw [Series.coeff_sum]
  simp only [placed,Expansion.array_place]
  rw [Finset.sum_ite_eq']
  by_cases he : h ∈ A.cut h
  · rw [ite_eq_left he]
  have : IsEmpty ↥(A.pieces h) := ⟨fun u => he (A.mem_cut.mpr ⟨⟨u.val,A.mem_pieces.mp u.2⟩,le_rfl⟩)⟩
  rw [ite_eq_right he, Expansion.array_empty, Series.coeff_zero]

theorem array_child (T : Expansion b F) (h : ℝ) :
    (T.array A).child h = (H.expansion h).array (A.child h) := by
  let χ := testCharacter K (n+1)
  have hχ := test_small K (n+1)
  let u := T.evaluation A χ hχ
  have hm (d) : Nonempty (Evaluation χ atTop (H.placed d) (H.term χ d)) := by
    have he : ((A.child d).place d).read χ (H.fn d) = H.term χ d :=
      funext fun y => funext fun t => Generators.read_place _ _ _ _ _ _
    rw [← he]
    exact ⟨(H.expansion d).evaluation _ χ hχ⟩
  obtain ⟨v⟩ := Evaluation.sum (A.cut h) (fun d _ => hm d)
  refine Series.ext fun a => ?_
  rw [Series.coeff_child,← placed_sum]
  refine u.through v _ fun e he => ?_
  have hle : head e ≤ h := le_of_not_gt fun hp => he.not_gt (lt_iff.mpr (.inl hp))
  filter_upwards [ball_mem_nhds b H.terms.pos] with y hy
  simpa only [Finset.sum_apply,truncate] using H.transition χ hχ hy tendsto_const_nhds h e hle

end HeadExpansion

theorem Generators.array_child (A : Generators (n+1) P I) (hf : ∀ p, AnalyticAt K (F p) (b,0)) (h : ℝ) :
    (A.array hf).child h = (A.child h).array (A.fn_analytic hf h) := by
  obtain ⟨H,hH⟩ := A.exists_jetHead hf
  have he := H.array_child (exists_expansion hf).some h
  change (A.array hf).child h = (A.child h).array (H.analytic h) at he
  simpa only [hH] using he

end Hilbert16.Flags.Generated

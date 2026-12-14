module

public import Hilbert16.Flags.RawConvolution
public import Hilbert16.Flags.GeneratedArray

@[expose] public section

/-! The convergent combination tree has the same germs as the full word expansion. -/

noncomputable section
open Function Set Filter Topology Metric
open scoped Classical
namespace Hilbert16.Transfer.Tree
open Flags Exponent Generated
variable {n q : ℕ} {Y P I : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [Fintype P] [Fintype I] {J : Set Y} {b : Y}
  {F : P → Space Y I ℂ → ℂ}

theorem zero_dim (A : Generators 0 P I) (T : Generated.Expansion b F) :
    T.coeff A 0 =ᶠ[𝓝 b] fun y => ∑ p, F p (y,0) := by
  have he : IsEmpty I := ⟨fun i => by
    have ht := A.pos i
    rw [Subsingleton.elim (A.step i) 0] at ht
    exact lt_irrefl _ ht⟩
  let χ : Character 0 ℝ ℂ := testCharacter ℂ 0
  have hin : A.inputs χ 0 = 0 := Subsingleton.elim _ _
  filter_upwards [ball_mem_nhds b T.pos] with y hy
  have h := T.grouped A χ hy (show ‖A.inputs χ 0‖ ≤ T.radius by simpa [hin] using T.pos.le)
  have hz := h.unique (hasSum_single 0 (fun a ha => (ha (Subsingleton.elim a 0)).elim))
  simpa [Generators.read,hin,show ∀ p, A.shift p = 0 from fun _ => Subsingleton.elim _ _] using hz.symm

theorem formal_generated (h : q ≤ n+1) (A : Generators q P I)
    (ha : ∀ y ∈ J, ∀ p, AnalyticAt ℂ (F p) (y,0)) (hb : b ∈ J) :
    (generated h A F).formal (Read.germ b hb) = A.array (ha b hb) := by
  induction q generalizing P I with
  | zero =>
    let G := fun y => ∑ p, F p (y,0)
    have hg : AnalyticOnNhd ℂ G J := (generated_legal h A ha) true
    let T := (exists_expansion (ha b hb)).some
    change (tip G).formal _ = T.array A
    refine Series.ext fun e => ?_
    rw [Subsingleton.elim e 0,formal_tip _ hg,Series.coeff_single]
    simp only [ite_true,Read.germ,dite_eq_left (hg b hb)]
    exact (AnalyticGerm.of_eq (hg b hb) (T.center A 0)).mpr (zero_dim A T).symm
  | succ q ih =>
    suffices ht : ∀ t, ((generated h A F).formal (Read.germ b hb)).child t = (A.array (ha b hb)).child t by
      exact Series.ext fun e => by simpa using congrArg (fun x : Generated.Array q ℂ b => x.coeff (tail e)) (ht (head e))
    intro t
    rw [formal_child _ (generated_legal _ _ ha),Generators.array_child]
    by_cases he : t ∈ range A.level
    · simp only [generated,next,ite_eq_left he]
      exact ih _ _ (fun y hy => A.fn_analytic (ha y hy) t)
    have hm : IsEmpty ↥(A.pieces t) := ⟨fun u => he ⟨u.val,A.mem_pieces.mp u.2⟩⟩
    simp only [generated,next,ite_eq_right he,formal_zero,Generators.array,Generated.Expansion.array_empty]

end Hilbert16.Transfer.Tree

module

public import Hilbert16.Elimination.ExpExpr
public import Hilbert16.Elimination.Weights

@[expose] public section

/-!
# Nested exponential expressions for actual flag scales

Ordinary affine forms occur as bounded backgrounds. The
growth order of the divergent scales is needed only when
taking limits.
-/

noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace Hilbert16.Elimination
open Flags

namespace Scales
variable {B : Box} {n : ℕ} (D : Scales B n)

def Exponential := ∀ i, ExpExpr (fun _ => (0:ℝ)) (D.Z i)

theorem Exponential.mono {D : Scales B n} (h : D.Exponential) (a : Exponent n) :
    ExpExpr (fun _ => (0:ℝ)) (D.monomial a) :=
  (ExpExpr.sum Finset.univ (fun i _ => (h i).smul (ofLex a i))).neg.exp

end Scales

namespace Flagged
variable {ι : Type} [Fintype ι] {a : ℕ → ι → ℝ} (C : Flagged a)

theorem scale_exp (j : Fin (C.n+1)) : ExpExpr (fun _ => (0:ℝ)) (C.scales j) := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    by_cases hd : C.layout.dep j
    · have hb : C.layout.background j ∈ Submodule.span ℝ (insert 1 (↑C.frame.ordinary : Set _)) := by
        rw [Layout.background,dite_eq_left hd]
        exact (C.layout.eqn _ hd).affine
      obtain ⟨L,c,hL⟩ := C.affine hb
      let H : C.box.Scalar := (∑ i, C.layout.coeff j i • C.scales i) + (fun q => L q.2 + c)
      have he : C.scales j = Real.exp ∘ H := by
        ext q
        simpa [H,Finset.sum_apply,hL] using C.scales_dep hd q
      have hu (i) : ExpExpr (fun _ => (0:ℝ)) (C.layout.coeff j i • C.scales i) := by
        by_cases hi : C.layout.coeff j i = 0
        · rw [hi,zero_smul]
          exact .const 0
        exact (ih i ((C.layout.coeff_le_child hi).trans_lt (C.layout.child_lt hd))).smul _
      rw [he]
      exact ((ExpExpr.sum _ fun i _ => hu i).add
        ((ExpExpr.input (L.comp (ContinuousLinearMap.snd ℝ _ _))).add (ExpExpr.const c))).exp
    let i : ↥C.frame.free := ⟨_,Finset.mem_sdiff.mpr ⟨(C.layout.index j).2,hd⟩⟩
    let L : C.box.X × C.box.Y →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)
    rw [show C.scales j = L from funext (C.scales_free hd)]
    exact .input L

theorem exponential : C.weights.Exponential := fun i => C.scale_exp i.rev

end Flagged
end Hilbert16.Elimination

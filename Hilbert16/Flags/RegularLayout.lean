module

public import Hilbert16.Flags.RegularField

@[expose] public section

/-!
# The convergent algebra of a saturated initial flag

The escaping variables present in the original affine frame
have logarithmic relations. Free coordinates introduced by
the subsequent logarithms are differentiated directly.
-/

noncomputable section
open Filter Function Set Topology
open scoped Classical
namespace Hilbert16.Elimination
open Flags

namespace Scales
variable {B : Box} {n : ℕ} (D : Scales B n)

def forms : Submodule ℝ B.Scalar where
  carrier := {f | ∃ (a : Exponent n) (L : B.Y →L[ℝ] ℝ) (c : ℝ),
    ∀ q, f q = -D.charge a q + (L q.2 + c)}
  zero_mem' := ⟨0,0,0,fun _ => by simp⟩
  add_mem' := by
    rintro f g ⟨a,A,c,ha⟩ ⟨b,L,d,hb⟩
    exact ⟨a+b,A+L,c+d,fun _ => by simp only [Pi.add_apply,ha,hb,charge_add,add_apply]; ring⟩
  smul_mem' := by
    rintro c f ⟨a,A,b,h⟩
    refine ⟨toLex (c • ofLex a),c • A,c*b,fun q => ?_⟩
    have he : D.charge (toLex (c • ofLex a)) = c • D.charge a := by
      change (∑ i, (c * ofLex a i) • D.Z i) = c • ∑ i, ofLex a i • D.Z i
      rw [Finset.smul_sum]
      simp only [smul_smul]
    simp only [Pi.smul_apply,he,h,smul_apply,smul_eq_mul]
    ring

theorem affine_mem (L : B.Y →L[ℝ] ℝ) (c : ℝ) : (fun q => L q.2 + c) ∈ D.forms :=
  ⟨0,L,c,fun _ => by simp⟩

theorem scale_mem (i : Fin n) : D.Z i ∈ D.forms := by
  let a : Exponent n := toLex (Pi.single i (-1))
  refine ⟨a,0,0,fun q => ?_⟩
  have he : D.charge a = -D.Z i := by
    change (∑ k, (Pi.single i (-1) : Fin n → ℝ) k • D.Z k) = _
    simp [Pi.single_apply,ite_smul]
  simp [he]

theorem regular_exp {f : B.Scalar} (h : f ∈ D.forms) : D.Regular (Real.exp ∘ f) := by
  obtain ⟨a,L,c,he⟩ := h
  have ha : AnalyticAt ℝ (fun y => Real.exp (L y + c)) B.b :=
    ((L.analyticAt _).add analyticAt_const).rexp
  refine ((D.regular_monomial a).mul (D.regular_ordinary ha)).congr (.of_forall fun q => ?_)
  simp only [monomial,Pi.mul_apply,comp_apply,he,Real.exp_add]

end Scales

namespace Flagged
variable {ι : Type} [Fintype ι] {a : ℕ → ι → ℝ} (C : Flagged a)
  {j : Fin (C.n+1)} {f : (ι → ℝ) → ℝ}

theorem node_form (h : f ∈ Submodule.span ℝ (insert 1 (↑C.frame.nodes : Set _))) :
    f ∘ C.back ∈ C.weights.forms := by
  induction h using Submodule.span_induction with
  | zero => exact C.weights.forms.zero_mem
  | add _ _ _ _ hf hg => exact C.weights.forms.add_mem hf hg
  | smul c _ _ hf => exact C.weights.forms.smul_mem c hf
  | mem z hz =>
    rcases hz with rfl | hz
    · exact ⟨0,0,1,fun _ => by simp⟩
    rcases Finset.mem_union.mp hz with hs | ho
    · obtain ⟨i,hi⟩ := C.layout.index.surjective ⟨z,hs⟩
      simpa only [weights,Fin.rev_rev,scales,Layout.scale,hi] using C.weights.scale_mem i.rev
    obtain ⟨L,b,he⟩ := C.affine (Submodule.subset_span (mem_insert_of_mem _ ho))
    exact ⟨0,L,b,fun q => by simp [he]⟩

theorem dependent_form (h : f ∈ C.frame.dependent) : Flags.log f ∘ C.back ∈ C.weights.forms := by
  refine C.node_form (Submodule.span_mono ?_ (C.layout.valid.triangular _ h))
  rintro z ((hz | hz) | hz)
  · exact Or.inr (Finset.mem_union_left _ hz.1)
  · exact Or.inr (Finset.mem_union_right _ hz)
  · exact Or.inl hz

theorem regular_dependent (h : f ∈ C.frame.dependent) : C.weights.Regular (f ∘ C.back) :=
  (C.weights.regular_exp (C.dependent_form h)).congr (.of_forall fun q =>
    Real.exp_log (C.back_mem q _ h))

theorem scale_derivatives (j : Fin (C.n+1)) : C.weights.Derivatives (C.scales j) := by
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
      have hu (i) : C.weights.Derivatives (C.layout.coeff j i • C.scales i) := by
        by_cases hi : C.layout.coeff j i = 0
        · rw [hi,zero_smul]
          simpa only [zero_apply,add_zero,Pi.zero_def] using Scales.Derivatives.affine C.weights 0 0
        exact (ih i ((C.layout.coeff_le_child hi).trans_lt (C.layout.child_lt hd))).smul _
      have hv : C.weights.Derivatives H :=
        (Scales.Derivatives.sum _ fun i _ => hu i).add
          (Scales.Derivatives.affine C.weights (L.comp (ContinuousLinearMap.snd ℝ _ _)) c)
      have hr : C.weights.Regular (C.scales j) := C.regular_dependent hd
      rw [he] at hr ⊢
      exact hv.exp hr
    let i : ↥C.frame.free := ⟨_,Finset.mem_sdiff.mpr ⟨(C.layout.index j).2,hd⟩⟩
    let L : C.box.X × C.box.Y →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)
    refine (Scales.Derivatives.affine C.weights L 0).congr (.of_forall fun q => ?_)
    simp only [add_zero]
    exact (C.scales_free hd q).symm

theorem differential : C.weights.Differential := fun i => C.scale_derivatives i.rev

theorem regular_initial (h : f ∈ Submodule.span ℝ (↑C.first.nodes : Set _)) :
    C.weights.Regular (f ∘ C.back) := by
  induction h using Submodule.span_induction with
  | zero => exact C.weights.regular_const 0
  | add _ _ _ _ hf hg => exact hf.add hg
  | smul c _ _ hf => exact hf.smul c
  | mem z hz =>
    rcases Finset.mem_union.mp hz with hs | ho
    · exact C.regular_dependent (C.logged hs)
    obtain ⟨L,c,he⟩ := C.affine (Submodule.subset_span (mem_insert_of_mem _ (C.reached.ordinary ho)))
    exact (C.weights.regular_ordinary ((L.analyticAt _).add analyticAt_const)).congr
      (.of_forall fun q => (he q).symm)

theorem regular_coord (i : ι) : C.weights.Regular (fun q => C.back q i) := by
  apply C.regular_initial (f := fun x => x i)
  rw [C.initial.span]
  exact Submodule.subset_span (Finset.mem_image_of_mem _ (Finset.mem_univ i))

end Flagged
end Hilbert16.Elimination

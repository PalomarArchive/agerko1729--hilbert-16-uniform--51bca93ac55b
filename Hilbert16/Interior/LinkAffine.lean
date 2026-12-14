module

public import Hilbert16.Flags.PhysicalInitial

@[expose] public section

/-! # Original linear forms involve only the dependent scales and ordinary parameters -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Bridge
open Elimination Flags
variable {n : ℕ} {z : ℕ → Fin n → ℝ} (C : Flagged z)

structure Affine (f : C.box.Scalar) where
  a : Fin (C.n+1) → ℝ
  support : ∀ i, a i ≠ 0 → C.layout.dep i
  u : C.box.Y →L[ℝ] ℝ
  c : ℝ
  equal : ∀ w, f w = (∑ i, a i * C.scales i w)+(u w.2+c)

theorem affine_span {f : (Fin n → ℝ) → ℝ} (h : f ∈ Submodule.span ℝ (↑C.first.nodes : Set _)) :
    Nonempty (Affine C (f ∘ C.back)) := by
  classical
  induction h using Submodule.span_induction with
  | zero => exact ⟨⟨0,by simp,0,0,by simp⟩⟩
  | mem v hv =>
    rcases Finset.mem_union.mp hv with hs|ho
    · have h := C.logged hs
      obtain ⟨i,hi⟩ := C.layout.index.surjective ⟨v,C.layout.valid.dep h⟩
      have he : C.layout.scale i = v := congrArg Subtype.val hi
      refine ⟨⟨Pi.single i 1,fun j hj => ?_,0,0,fun w => ?_⟩⟩
      · have he' : j = i := by by_contra hn; simp [hn] at hj
        subst j
        change C.layout.scale i ∈ C.frame.dependent
        rwa [he]
      simp [Pi.single_apply,ite_mul,Flagged.scales,he]
    obtain ⟨u,c,h⟩ := C.affine (Submodule.subset_span (mem_insert_of_mem _ (C.reached.ordinary ho)))
    exact ⟨⟨0,by simp,u,c,by simpa using h⟩⟩
  | add x y _ _ hx hy =>
    obtain ⟨A⟩ := hx
    obtain ⟨B⟩ := hy
    refine ⟨⟨A.a+B.a,fun i hi => ?_,A.u+B.u,A.c+B.c,fun w => ?_⟩⟩
    · by_cases hh : A.a i = 0
      · exact B.support _ (by simpa [hh] using hi)
      exact A.support _ hh
    change (x ∘ C.back) w+(y ∘ C.back) w = _
    simp only [A.equal,B.equal,Pi.add_apply,add_apply,add_mul,Finset.sum_add_distrib]
    ring
  | smul c x _ hx =>
    obtain ⟨A⟩ := hx
    refine ⟨⟨c • A.a,fun i hi => A.support i (fun h => hi (by simp [h])),c • A.u,c*A.c,fun w => ?_⟩⟩
    change c*(x ∘ C.back) w = _
    simp only [A.equal,Pi.smul_apply,smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum]
    ring

theorem affine_linear (q : (Fin n → ℝ) →L[ℝ] ℝ) : Nonempty (Affine C (q ∘ C.back)) := by
  classical
  apply affine_span
  rw [C.initial.span]
  have he : ⇑q = ∑ i : Fin n, q (Pi.single i 1) • (fun x : Fin n → ℝ => x i) := by
    ext x
    nth_rw 1 [← Complexify.sum_basis x]
    rw [map_sum]
    simp only [Finset.sum_apply,Pi.smul_apply,map_smul,smul_eq_mul,mul_comm]
    congr!
  rw [he]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

end Hilbert16.Interior.Bridge

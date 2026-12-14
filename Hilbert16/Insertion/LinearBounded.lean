module

public import Hilbert16.Flags.RegularLayout

@[expose] public section

/-! Bounded linear arguments of the original tuple are affine functions of
the ordinary coordinates throughout the saturated chart. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Bridge
open Elimination Flags
variable {X : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {n : ℕ} {z : ℕ → Fin n → ℝ} (C : Flagged z)

open scoped Classical

theorem coord_form (i : Fin n) : (fun w => C.back w i) ∈ C.weights.forms := by
  have h : (fun x => x i) ∈ Submodule.span ℝ (↑C.first.nodes : Set ((Fin n → ℝ) → ℝ)) := by
    rw [C.initial.span]
    exact Submodule.subset_span (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  refine C.node_form (f := fun x => x i) (Submodule.span_mono ?_ h)
  intro u hu
  refine mem_insert_of_mem 1 ?_
  rcases Finset.mem_union.mp hu with h|h
  · exact Finset.mem_union_left _ (C.reached.scales h)
  exact Finset.mem_union_right _ (C.reached.ordinary h)

theorem linear_form (L : (Fin n → ℝ) →L[ℝ] ℝ) : L ∘ C.back ∈ C.weights.forms := by
  have he : L ∘ C.back = ∑ i, L (Pi.single i 1) • (fun w => C.back w i) := by
    funext w
    simp only [comp_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    have hs : C.back w = ∑ i, C.back w i • Pi.single i 1 := by
      funext j
      simp [Pi.single_apply,mul_ite]
    nth_rw 1 [hs]
    simp only [map_sum,map_smul,smul_eq_mul,mul_comm]
  rw [he]
  exact C.weights.forms.sum_mem fun i _ => C.weights.forms.smul_mem _ (coord_form C i)

theorem scalar_bounded (L : (Fin n → ℝ) →L[ℝ] ℝ) {M : ℝ} (h : ∀ᶠ i in atTop, ‖L (z (C.σ i))‖ ≤ M) :
    ∃ (A : C.box.Y →L[ℝ] ℝ) (c : ℝ), ∀ w, L (C.back w) = A w.2 + c := by
  obtain ⟨a,A,c,he⟩ := linear_form C L
  have hb : ∀ᶠ i in atTop, L (C.back (C.box.atHit i)) ∈ Icc (-M) M := by
    filter_upwards [h,C.domain] with i hi hh
    rw [C.hit,C.back_coords hh]
    exact abs_le.mp hi
  obtain ⟨y,_,σ,hs,hv⟩ := isCompact_Icc.tendsto_subseq' hb.frequently
  have ht : Tendsto (C.weights.charge a ∘ C.box.atHit ∘ σ) atTop (𝓝 (A C.box.b + c - y)) := by
    have hi := ((((A.continuous.tendsto _).comp C.box.hy).add_const c).comp hs.tendsto_atTop).sub hv
    refine hi.congr' (Eventually.of_forall fun i => ?_)
    have hh := he (C.box.atHit (σ i))
    change A _ + c - (L ∘ C.back) (C.box.atHit (σ i)) = _
    rw [hh]
    change A _ + c - (-_ + (A (C.box.y (σ i)) + c)) = C.weights.charge a (C.box.atHit (σ i))
    ring
  have hp := C.box.hits.comp hs.tendsto_atTop
  rcases lt_trichotomy a 0 with ha|rfl|ha
  · have hh := (C.weights.charge_grows (neg_pos.mpr ha) _).comp hp
    rw [C.weights.charge_neg] at hh
    exact (not_tendsto_nhds_of_tendsto_atTop hh _ ht.neg).elim
  · exact ⟨A,c,fun w => by simpa only [comp_apply,Scales.charge_zero,Pi.zero_apply,neg_zero,zero_add] using he w⟩
  exact (not_tendsto_nhds_of_tendsto_atTop ((C.weights.charge_grows ha _).comp hp) _ ht).elim

theorem linear_bounded (L : (Fin n → ℝ) →L[ℝ] X) {M : ℝ} (h : ∀ᶠ i in atTop, ‖L (z (C.σ i))‖ ≤ M) :
    ∃ (A : C.box.Y →L[ℝ] X) (c : X), ∀ w, L (C.back w) = A w.2 + c := by
  let e : X ≃L[ℝ] (Fin (Module.finrank ℝ X) → ℝ) := (LinearEquiv.ofFinrankEq X (Fin (Module.finrank ℝ X) → ℝ) (by simp)).toContinuousLinearEquiv
  let p := fun j => (ContinuousLinearMap.proj j).comp e.toContinuousLinearMap
  have hh (j) : ∀ᶠ i in atTop, ‖((p j).comp L) (z (C.σ i))‖ ≤ ‖p j‖ * M :=
    h.mono fun i hi => ((p j).le_opNorm _).trans (mul_le_mul_of_nonneg_left hi (norm_nonneg _))
  choose A c ha using fun j => scalar_bounded C ((p j).comp L) (hh j)
  refine ⟨e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi A),e.symm c,fun w => ?_⟩
  apply e.injective
  rw [map_add,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,e.apply_symm_apply,e.apply_symm_apply]
  exact funext fun j => ha j w

end Hilbert16.Interior.Bridge

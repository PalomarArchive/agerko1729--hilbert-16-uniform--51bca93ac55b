module

public import Hilbert16.Insertion.CursorPoints

@[expose] public section

/-! Each solved regular row adds an independent linear condition.
Equality of the final ranks forces the entire vector to vanish. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable {B : Box} (F : B.X × B.Y → E)

def zeroRows : Submodule ℝ (StrongDual ℝ E) where
  carrier := {v | ∀ᶠ z in B.nearby, v (F z) = 0}
  zero_mem' := by simp
  add_mem' h k := by
    simp only [mem_ofPred_eq] at h k ⊢
    filter_upwards [h,k] with z h k; rw [add_apply,h,k,zero_add]
  smul_mem' a b h := by
    simp only [mem_ofPred_eq] at h ⊢
    filter_upwards [h] with z h; rw [smul_apply,h,smul_zero]

variable {A : B.Axis} {t : A.rest.Scalar} {g : B.Scalar}

theorem more_rows (r : E →L[ℝ] ℝ) (h : A.RootGraph ((r ∘ F)/g) t)
    (hg : ∀ᶠ z in B.nearby, g z ≠ 0) :
    Module.finrank ℝ (zeroRows (B := B) F) < Module.finrank ℝ (zeroRows (B := A.rest) (F ∘ A.plan t)) := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_of_ne (fun _ hu => h.nearby.eventually hu) ?_
  intro he
  have hh : r ∈ zeroRows (B := A.rest) (F ∘ A.plan t) := by
    filter_upwards [h.zero,h.nearby.eventually hg] with z hz hg
    exact (div_eq_zero_iff.mp hz).resolve_right hg
  rw [← he] at hh
  change ∀ᶠ z in B.nearby, r (F z) = 0 at hh
  have hf : (r ∘ F)/g =ᶠ[B.nearby] 0 := hh.mono fun z hy => by change r (F z) / g z = 0; rw [hy,zero_div]
  obtain ⟨d,hd,hs⟩ := h.simple
  have ht : ∀ᶠ z in B.ranges, Scales.jet ((r ∘ F)/g) 1 A.dir z = 0 := by
    filter_upwards [eventually_bind.mp hf] with z hz
    have hc : DifferentiableAt ℝ ((r ∘ F)/g) z := (differentiableAt_const (0:ℝ)).congr_of_eventuallyEq hz
    rw [Scales.jet_one_eq_diff hc,Scales.diff,EventuallyEq.fderiv_eq (𝕜 := ℝ) hz]
    simp
  exact hd (tendsto_nhds_unique (hs.comp B.hits) (tendsto_const_nhds.congr' ((B.hits.eventually ht).mono fun _ hi => hi.symm)))

theorem rows_vanish (h : Module.finrank ℝ E ≤ Module.finrank ℝ (zeroRows (B := B) F)) :
    F =ᶠ[B.nearby] 0 := by
  have he : zeroRows (B := B) F = ⊤ := Submodule.eq_top_of_finrank_eq (le_antisymm
    (Submodule.finrank_le _) (by rwa [finrank_strongDual]))
  let b := Module.finBasis ℝ E
  have hc i : ∀ᶠ z in B.nearby, b.coord i (F z) = 0 := by
    change (b.coord i).toContinuousLinearMap ∈ zeroRows (B := B) F
    rw [he]; trivial
  filter_upwards [eventually_all.mpr hc] with z hz
  apply b.repr.injective
  ext i
  simpa using hz i

end Hilbert16.Insertion

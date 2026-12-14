module

public import Hilbert16.Interior.SceneLogState

@[expose] public section

/-! # Detecting small, bounded, and large logarithmic gains by analytic tests -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Dulac Projection

variable {α : Type} {U : Generic α} {f g : Point α → ℝ}

theorem Track.congr (h : Track U f) (he : f =ᶠ[U.tested] g) : Track U g := by
  obtain ⟨S,hs⟩ := h
  obtain ⟨T,ht⟩ := U.patch he
  let J := S.inter T
  exact ⟨J,(hs.restrict J.decides.yes (fun _ _ h => ⟨h.1,h.2.1⟩)).congr (fun _ _ h => ht _ _ ⟨h.1,h.2.2⟩)⟩

theorem Track.parameter (U : Generic α) (b : α → ℝ) : Track U (fun x => b x.1) :=
  ⟨Patch.whole U,Known.parameter (Patch.whole U).decides.yes b⟩

theorem Track.inv (h : Track U f) : Track U (fun x => (f x)⁻¹) := by
  obtain ⟨A,hA⟩ := h
  exact ⟨A,hA.inv⟩

theorem Track.trichotomy (h : Track U f) (hp : ∀ᶠ x in U.tested, 0 < f x) :
    Tendsto f U.tested (𝓝 0) ∨ Tendsto (fun x => (f x)⁻¹) U.tested (𝓝 0) ∨
      ∃ l, 0 < l ∧ Tendsto f U.tested (𝓝 l) := by
  by_cases h₀ : Tendsto f U.filter (𝓝 0)
  · exact .inl (h.lift h₀)
  obtain ⟨_,l,hl⟩ := reciprocal_limit h₀
  by_cases hh : l = 0
  · exact .inr (.inl (h.inv.lift (hh ▸ hl)))
  have he : Tendsto f U.filter (𝓝 l⁻¹) := by simpa only [inv_inv] using hl.inv₀ hh
  have hv : 0 ≤ l⁻¹ := ge_of_tendsto he ((hp.filter_mono U.tested_le).mono fun _ h => h.le)
  exact .inr (.inr ⟨l⁻¹,lt_of_le_of_ne hv (inv_ne_zero hh).symm,h.lift he⟩)

theorem Clock.track_exp (C : Clock U) (q : ℚ) : Track U (fun x => Real.exp ((q:ℝ)*C.log x)) := by
  refine (C.expr_offset.absPower q).trace.track.congr ?_
  filter_upwards [U.from_base.eventually C.abs_eq,U.from_base.eventually C.positive] with x h he
  change |C.offset (project x)|^(q:ℝ) = _
  rw [Clock.offset,← h,Real.rpow_def_of_pos (show 0 < C.τ (project x) from he),mul_comm]
  rfl

theorem Coordinate.track_exp (D : Coordinate U) (q : ℚ) :
    Track U (fun x => Real.exp ((q:ℝ)*D.log x)) := by
  obtain ⟨I,hI⟩ := D.track
  have he : Track U (fun x => |D.sample x|^(q:ℝ)) := ⟨I,hI.abs.rpow (fun _ _ _ => abs_nonneg _) q⟩
  refine he.congr ?_
  filter_upwards [D.nz] with x hx
  rw [Real.rpow_def_of_pos (abs_pos.mpr hx),Real.log_abs,mul_comm]
  rfl

end Hilbert16.Interior.Scene


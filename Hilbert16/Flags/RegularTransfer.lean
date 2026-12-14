module

public import Hilbert16.Flags.CanonicalSlice
public import Hilbert16.Flags.BoundedRead

@[expose] public section

/-! The canonical transfer ring contains the ordinary convergent flag algebra. -/

noncomputable section
open Function Filter Set Topology
open scoped Classical
namespace Hilbert16.Elimination.Flagged
open Flags Generated SliceMap
variable {ι I : Type} [Fintype ι] [Fintype I] {x : ℕ → ι → ℝ} (C : Flagged x)
  {f : C.box.Scalar}

theorem ready_args {s : I → Exponent (C.n+1)} (hs : ∀ i, 0 < s i)
    {F : Space C.box.Y I ℝ → ℝ} (hf : AnalyticAt ℝ F (C.box.b,0)) :
    C.standardSlice.Ready (F ∘ C.weights.args s) (F (C.box.b,0)) := by
  let J := ↥C.frame.ordinary ⊕ I
  let g : J → C.box.Scalar := Sum.elim (fun j w => w.2 j) (fun i => C.weights.monomial (s i))
  let c : J → ℝ := Sum.elim C.box.b 0
  let read : (J → ℝ) → Space C.box.Y I ℝ := fun v => (v ∘ Sum.inl,v ∘ Sum.inr)
  have ha : AnalyticAt ℝ read c :=
    (AnalyticAt.pi (fun j => (ContinuousLinearMap.proj (.inl j) : (J → ℝ) →L[ℝ] ℝ).analyticAt _)).prod
      (AnalyticAt.pi (fun i => (ContinuousLinearMap.proj (.inr i) : (J → ℝ) →L[ℝ] ℝ).analyticAt _))
  have hg : ∀ j, C.standardSlice.Ready (g j) (c j) := by
    rintro (j|i)
    · exact C.ready_ordinary ((ContinuousLinearMap.proj j : C.box.Y →L[ℝ] ℝ).analyticAt _)
    exact C.standardSlice.ready_monomial (hs _)
  exact Ready.analytic hg (hf.comp_of_eq ha rfl)

theorem ready_read (h : C.weights.AnalyticRead f) : ∃ c, C.standardSlice.Ready f c := by
  obtain ⟨I,hI,s,F,hs,hF,he⟩ := h
  exact ⟨_,(C.ready_args hs hF).congr he⟩

theorem ready_bounded_regular (h : C.weights.Regular f) (hb : C.box.BoundedValues f) :
    ∃ c, C.standardSlice.Ready f c :=
  C.ready_read (h.read C.differential.analytic hb)

theorem ready_normalized_regular (h : C.weights.Regular f) (P : C.weights.First f) :
    C.standardSlice.Ready (C.weights.normalize P.order f) (P.coeff C.box.b) := by
  obtain ⟨c,hc⟩ := C.ready_read (h.normalize_read C.differential.analytic P)
  have : C.box.ranges.NeBot := C.box.hits.neBot
  have he := tendsto_nhds_unique (hc.limit.mono_left C.box.ranges_le_nearby) P.limit.self_of_nhds
  exact he ▸ hc

theorem regular_transfer (h : C.weights.Regular f) :
    (f : Germ C.box.nearby ℝ) ∈ C.standardSlice.functions := by
  obtain ⟨P,I,hP,hI,A,F,hF,he⟩ := h
  let v := fun p => C.weights.monomial (A.shift p) * (F p ∘ C.weights.args A.step)
  have hv : C.weights.generated A F = ∑ p, v p := by funext q; rw [Finset.sum_apply]; rfl
  rw [← Germ.coe_eq.mpr he,hv]
  change Germ.coeRingHom C.box.nearby (∑ p, v p) ∈ _
  rw [map_sum]
  exact C.standardSlice.functions.sum_mem fun p _ => C.standardSlice.functions.mul_mem
    (C.standardSlice.monomial_mem (A.shift p)) (C.ready_args A.pos (hF p)).mem

theorem initial_transfer (i : ι) :
    ((fun q => C.back q i) : Germ C.box.nearby ℝ) ∈ C.standardSlice.functions :=
  C.regular_transfer (C.regular_coord i)

end Hilbert16.Elimination.Flagged

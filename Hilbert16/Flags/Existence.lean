module

public import Hilbert16.Flags.Chart

@[expose] public section

/-!
# Initial flag charts for escaping sequences

This combines the constructions of Lemma 4.1 and Proposition 4.5
with the regularity part of Lemma 4.10. No ultrafilter appears in
the result about a given real sequence.
-/

open Filter Asymptotics Set
open scoped Topology Classical

namespace Hilbert16.Flags

variable {α : Type*}

theorem exists_escaping_ultrafilter (a : ℕ → α) (x : α → ℝ)
    (h : ¬ BddAbove (range (x ∘ a))) :
    ∃ u : Ultrafilter α, (u : Filter α) ≤ map a atTop ∧ Tendsto x u atTop := by
  have hm : ∀ n : ℕ, ∃ m ≥ n, (n : ℝ) ≤ x (a m) := by
    intro n
    obtain ⟨b, hb⟩ := ((finite_Iio n).image (x ∘ a)).bddAbove
    obtain ⟨_, ⟨m, rfl⟩, hmax⟩ := not_bddAbove_iff.mp h (max b n)
    refine ⟨m, le_of_not_gt (fun hn => ?_), (le_max_right _ _).trans hmax.le⟩
    exact hmax.not_ge ((hb ⟨m, hn, rfl⟩).trans (le_max_left _ _))
  choose σ hσ hx using hm
  have hσ' := tendsto_atTop_mono hσ tendsto_id
  have hx' := tendsto_atTop_mono hx tendsto_natCast_atTop_atTop
  let l := map (a ∘ σ) atTop
  let u := Ultrafilter.of l
  have hu : (u : Filter α) ≤ l := Ultrafilter.of_le l
  have ha : l ≤ map a atTop := by
    rw [show l = map a (map σ atTop) from map_map.symm]
    exact map_mono hσ'
  have ht : Tendsto x l atTop := tendsto_map'_iff.mpr hx'
  exact ⟨u, hu.trans ha, ht.mono_left hu⟩

/-- A finite linear combination of convergent functions is convergent. -/
theorem tendsto_of_span {l : Filter α} {S : Set (α → ℝ)} {x : α → ℝ}
    (hs : ∀ y ∈ S, ∃ c, Tendsto y l (𝓝 c)) (hx : x ∈ Submodule.span ℝ S) :
    ∃ c, Tendsto x l (𝓝 c) := by
  induction hx using Submodule.span_induction with
  | mem _ h => exact hs _ h
  | zero => exact ⟨0, tendsto_const_nhds⟩
  | add _ _ _ _ h k => exact ⟨_, h.choose_spec.add k.choose_spec⟩
  | smul c _ _ h => exact ⟨_, h.choose_spec.const_mul c⟩

/-- Lemma 4.1 and Proposition 4.5. The given unbounded coordinate
escapes on the subsequence. Both the linear and saturated frames
retain every independent direction. -/
theorem exists_saturated_chart {ι : Type*} [Fintype ι] (a : ℕ → ι → ℝ) (i : ι)
    (hi : ¬ BddAbove (range (fun n => |a n i|))) :
    ∃ (σ : ℕ → ℕ) (f g : Frame (ι → ℝ)), StrictMono σ ∧
      let k := map (a ∘ σ) atTop
      Tendsto (fun n => |a (σ n) i|) atTop atTop ∧
      f.Initial ∧ f.Valid k ∧ f.scales.Nonempty ∧
      (∃ e : (ι → ℝ) ≃L[ℝ] f.Space, ⇑e = f.chart) ∧
      Frame.Reaches k f g ∧ f.scales ⊆ g.dependent ∧ g.Saturated k ∧ g.Decided k ∧
      g.coords.card = Fintype.card ι ∧ ∀ x ∈ g.domain, Function.Bijective (fderiv ℝ g.chart x) := by
  obtain ⟨u, hu, ht⟩ := exists_escaping_ultrafilter a (fun x => |x i|) hi
  obtain ⟨σ, f, g, hm, htk, hd, hc, hsp, hv, hr, hdep, hs, he⟩ :=
    exists_initial_frame a (projections ι) u hu (Records.tendsto ht)
  let k := map (a ∘ σ) atTop
  have hinit : f.Initial := ⟨hd, hc.trans Finset.card_image_le, hsp⟩
  have hne : f.scales.Nonempty := by
    by_contra hn
    have hpi : (fun x : ι → ℝ => x i) ∈ Submodule.span ℝ (↑f.nodes : Set ((ι → ℝ) → ℝ)) := by
      rw [hsp]
      exact Submodule.subset_span (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    simp only [Frame.nodes, Finset.not_nonempty_iff_eq_empty.mp hn, Finset.empty_union] at hpi
    obtain ⟨c, hc⟩ := tendsto_of_span hv.ordinary hpi
    exact not_tendsto_nhds_of_tendsto_atTop htk _ hc.abs
  exact ⟨σ, f, g, hm, tendsto_map'_iff.mp htk, hinit, hv, hne,
    hinit.linearEquiv hv, hr, hdep, hs, he, hr.regular hinit⟩

end Hilbert16.Flags

module

public import Hilbert16.Elimination.DividedBound

@[expose] public section

/-! Changing a bounded transverse input by a vanishing amount
does not change the divided Taylor limit. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Elimination.Contact
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {l : Filter P} {f : P × ℝ → ℝ} {t : ℝ} {m : ℕ} (C : Contact l f t m)
  {ι : Type*} {s : Filter ι} {p : ι → P} {r u v : ι → ℝ} {a M : ℝ}

theorem divided_change (hp : Tendsto p s l) (hr : Tendsto r s (𝓝 0)) (hn : ∀ᶠ i in s, r i ≠ 0)
    (hu : Tendsto u s (𝓝 a)) (hv : Tendsto v s (𝓝 a))
    (hM : ∀ᶠ i in s, C.H (p i) / r i^(2*m.factorial) ≤ M) :
    Tendsto (fun i => C.divided (p i) (r i) (u i) - C.divided (p i) (r i) (v i)) s (𝓝 0) := by
  intro S hS
  rw [mem_map]
  refine mem_iff_ultrafilter.mpr fun U hU => ?_
  let q j i := quotients m (C.coeff (p i)) (r i) j
  have hh (j : ℕ) : ∃ c : ℝ, j < m-1 → Tendsto (q j) (U : Filter ι) (𝓝 c) := by
    by_cases hj : j < m-1
    swap
    · exact ⟨0,fun h => (hj h).elim⟩
    have he : ∀ᶠ i in (U : Filter ι), q j i ∈ Icc (-max 1 M) (max 1 M) := by
      filter_upwards [hM.filter_mono hU] with i hi
      apply abs_le.mp
      have hk : mass m (quotients m (C.coeff (p i)) (r i)) ≤ M := by rw [mass_rescale]; exact hi
      exact bounded_coeff hj hk
    obtain ⟨b,_,hb⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map (q j)) he
    exact ⟨b,fun _ => hb⟩
  choose c hc using hh
  have ht {w : ι → ℝ} (hw : Tendsto w s (𝓝 a)) :=
    C.divided_limit (hp.mono_left hU) (hr.mono_left hU) (hn.filter_mono hU) (hw.mono_left hU) hc
  have hz := (ht hu).sub (ht hv)
  rw [sub_self] at hz
  exact hz hS

end Hilbert16.Elimination.Contact

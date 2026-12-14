module

public import Hilbert16.Passage.Sinh

@[expose] public section

/-! §6.16, including the cutoff boundary where the slope ceases to
be large. The parameter of the harmonic weight varies with the target.
The constant of the resulting estimate does not. -/

noncomputable section

namespace Hilbert16.Flags.Layout.Passage

open Set Filter Topology Maximum CauchyGreen

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {i : Fin (n+1)} {G : Expansion.Level}
  {H : L.Passage a b i G} {d : ℝ} {z w : ℂ} {ψ : ℂ → ℂ}

namespace Operating
variable (D : H.Operating ψ d)
include D

lemma cut (hz : z ∈ H.closedWindow d) (hf : L.realPath a b i d + 3 ≤ L.realPath a b i z.re)
    (hw : w ∈ frontier (H.window d)) (hp : 0 < (H.coordinate ψ z w).re)
    (hc : |(H.coordinate ψ z w).im| < Real.pi / 2) :
    Nonempty (G.Direct w (sinhWeight (H.amplitude z) (H.coordinate ψ z) w).re H.bounds.budget) := by
  have hh := H.window_closure D.forward (frontier_subset_closure hw)
  rcases H.window_frontier D.forward hw with he | he | he
  · have hu := (D.coord_bounds (z := z) hh).2
    rw [he] at hu
    nlinarith [H.κ_pos]
  · have hu := (D.angle_bounds (z := z) hh).1
    rw [he] at hu
    linarith only [hu,hc,H.span_eq,H.κ_small,Real.pi_lt_four]
  have hs := sub_nonpos.mp he.le
  have ht := (D.active _ hh.1).bounded (D.outer _ hh).1 (.inl (D.outer _ hh).2) hs
  exact direct_mono ht ((D.weight_bound hz hh hp.le).trans
    (mul_le_mul_of_nonneg_right H.small_bounds.2.1 (D.junction_pos hh).le)) le_rfl

/-- Realization of a tube estimate, with the same prefactor for every
receding target in the short slab. -/
theorem tube (hz : z ∈ H.window d) (hf : L.realPath a b i d + 3 ≤ L.realPath a b i z.re)
    (hshort : H.height z ≤ 3) :
    Nonempty (G.Tube z (H.decayRate * L.junctionWeight a b i z.re) H.prefactor) := by
  let X := L.realPath a b i z.re
  have hcl := H.window_closure D.forward
  have hw : H.window d ⊆ H.closedWindow d := subset_closure.trans hcl
  have hband : H.closedWindow d ⊆ H.P.W := fun _ hh => D.mem hh
  have hsub := hw.trans hband
  have hinner := hcl.trans hband
  have hz' := hw hz
  let E := H.bounds.E.restrict hsub
  have ha : 0 ≤ H.amplitude z := (mul_pos H.small_pos (D.junction_pos hz')).le
  have he := D.coord_bounds (z := z) hz'
  have hr := (D.angle_bounds (z := z) hz').2
  have hh := D.large _ hz'.1
  refine tube_of_region (T := 2*X) (x := H.κ) (y := 1) (b := H.P.b) (C := H.bounds.budget)
    (H.window_open D.forward) H.P.width ?_ (D.hol_coord z) (D.escape_coord z)
    (H.bounds.smooth.mono (subset_closure.trans hinner)) (H.bounds.smooth.continuousOn.mono hinner)
    E ha ?_ ?_ ?_ ?_ hz H.κ_pos ?_ ?_ ?_ (by linarith [Real.pi_gt_three]) ?_ ?_
  · intro w hw'
    exact ⟨(D.active _ (hw hw').1).height,H.P.strip _ (D.outer _ (hw hw')).1⟩
  · intro w hw' k hk
    exact (D.weight_bound hz' (hw hw'.1) hw'.2.1.le).trans (D.cost w (hw hw'.1) k hk)
  · intro w hw'
    exact direct_mono (D.direct (hcl hw'.1)) (Real.exp_pos _).le le_rfl
  · intro w hw' ht
    exact direct_mono (D.direct (hcl hw'.1)) (D.far_bound hz' (hcl hw'.1) ht) le_rfl
  · intro w hw' hu _ hv
    exact D.cut hz' hf hw' hu hv
  · linarith only [he.1]
  · unfold X
    linarith only [hh,he.2,H.κ_small]
  · nlinarith only [hr,hshort,H.κ_pos,H.κ_small]
  · have ht : H.decayRate ≤ H.tubeRate := min_le_left _ _
    refine (mul_le_mul_of_nonneg_right ht (D.junction_pos hz').le).trans_eq ?_
    unfold tubeRate amplitude
    ring
  · change H.tubeBudget ≤ Real.exp H.prefactor
    exact (show H.tubeBudget ≤ H.prefactor from le_max_right _ _).trans
      (by linarith [Real.add_one_le_exp H.prefactor])

end Operating

variable (H)

/-- Both branches, simultaneously on the entire faster sector in
which the vertical distance times the rate is at most three. -/
theorem atPoint (D : H.Operating ψ d) {z : ℂ} (h₁ : d < z.re)
    (h₂ : L.realPath a b i d+3 ≤ L.realPath a b i z.re)
    (ho : z ∈ H.P.O) (hs : L.FirstSector a b H.B H.C i z) (hc : H.height z ≤ 3) :
    Nonempty (G.Direct z (H.decayRate * L.junctionWeight a b i z.re) H.prefactor) ∨
      Nonempty (G.Tube z (H.decayRate * L.junctionWeight a b i z.re) H.prefactor) := by
  by_cases hh : L.speedAt a b i z.re ≤ H.steep * L.rate a b (prev i) z.re
  · left
    have ht := (D.active _ h₁.le).bounded ho (.inr hs) hh
    exact direct_mono ht (mul_le_mul_of_nonneg_right (min_le_right _ _)
      ((H.along.track.log i).weight_pos (D.forward.trans h₁.le)).le) (le_max_left _ _)
  right
  exact D.tube ⟨h₁,by linarith [H.span_large],sub_pos.mpr (lt_of_not_ge hh)⟩ h₂ hc

theorem dichotomy (hw : H.Wide ψ d) (hK : 2*H.span ≤ H.K) :
    ∃ e : ℝ, ∀ z, e ≤ z.re → z ∈ H.P.O → L.FirstSector a b H.B H.C i z → H.height z ≤ 3 →
      Nonempty (G.Direct z (H.decayRate * L.junctionWeight a b i z.re) H.prefactor) ∨
        Nonempty (G.Tube z (H.decayRate * L.junctionWeight a b i z.re) H.prefactor) := by
  obtain ⟨d,D⟩ := H.operating hw hK
  obtain ⟨e,he⟩ := eventually_atTop.mp ((eventually_gt_atTop d).and
    ((H.along.grows i).eventually_ge_atTop (L.realPath a b i d + 3)))
  exact ⟨e,fun z hz => H.atPoint D (he _ hz).1 (he _ hz).2⟩

/-- Step 2 of §6.6 on a fixed path. The collars may be arbitrary
subsets of the short sector satisfying the listed point conditions. -/
theorem targets {F : Expansion.Collars ℂ} (hw : H.Wide ψ d) (hK : 2*H.span ≤ H.K)
    (hc : ∀ᶠ ε in 𝓝[>] 0, Tendsto Complex.re (F.points ε) atTop ∧
      ∀ᶠ z in F.points ε, z ∈ H.P.O ∧ L.FirstSector a b H.B H.C i z ∧ H.height z ≤ 3 ∧
        F.V z = L.junctionWeight a b i z.re) : G.Targets F := by
  obtain ⟨e,he⟩ := H.dichotomy hw hK
  refine ⟨H.decayRate,H.decay_pos,?_⟩
  filter_upwards [hc] with ε hh
  refine ⟨H.prefactor,?_⟩
  filter_upwards [hh.1.eventually_ge_atTop e,hh.2] with z hz h
  rw [h.2.2.2]
  exact he z hz h.1 h.2.1 h.2.2.1

end Hilbert16.Flags.Layout.Passage


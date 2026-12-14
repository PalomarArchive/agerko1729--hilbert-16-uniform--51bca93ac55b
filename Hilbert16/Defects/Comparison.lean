module

public import Hilbert16.Defects.Leading

@[expose] public section

/-! The two regimes of a defect comparison (§§5.9–5.16). -/

noncomputable section

namespace Hilbert16.Defects

open Set Filter Topology

lemma factor_nonneg (K : ℝ) : 0 ≤ factor K := by unfold factor; positivity

namespace Weight

variable {S : Set ℝ} {K M : ℝ} {N : ℕ} {A : Point S K} (H : Weight A N)

lemma U_le : H.U ≤ (factor K + 1) * H.U :=
  le_mul_of_one_le_left H.pos.le (by linarith [factor_nonneg K])

lemma factor_le : factor K * H.U ≤ (factor K + 1) * H.U :=
  mul_le_mul_of_nonneg_right (by linarith) H.pos.le

/-- The ordinary comparison uses the adjacent-gap weight at the defect. When
vertical drift is too large, the surviving real part itself pays the cost. -/
structure Core (H : Weight A N) (M : ℝ) : Prop where
  envelope : Real.exp (A.τ.val A.u / 2) ≤ H.U
  difference : min (A.g.val A.u - K ^ 3) (A.τ.val A.u) ≤ H.R - A.τ.val A.u
  tube : 1 ≤ K * A.η → |A.t| * A.T ≤ K → A.V ≤ (factor K + 1) * H.U
  regimes : A.x * A.g.weight A.u ≤ (factor K + 1) * H.U ∨
    (A.x * Real.exp (H.R / 2) ≤ H.U ∧ major (A.τ.val A.u) ≤ H.R / 2 ∧
      ∃ L : Cutoff H M, ¬ A.T ≤ L.h.val A.u)

lemma core_small (hl : H.Loss) (hR : H.F - K ^ 3 ≤ H.R) : H.Core M := by
  have h := H.secondary.lower
  unfold Point.T at h
  exact ⟨H.small_envelope hl hR, (min_le_left _ _).trans (by linarith),
    fun hη _ => (H.small_tube hR hη).trans H.factor_le, .inl ((H.small_ratio hR).trans H.factor_le)⟩

lemma core_cutoff (hl : H.Loss) (L : Cutoff H M)
    (hR : 8 * force H.F ≤ H.R) (hh : L.h.val A.u ≤ force H.F) : H.Core M := by
  have hτ := A.one_le_τ
  by_cases he : A.T ≤ L.h.val A.u
  · have ht := he.trans hh
    have hm := A.τ_le_T.trans ht
    refine ⟨H.large_envelope hl hR hm, (min_le_right _ _).trans (by linarith),
      fun _ _ => (H.large_tube hl hR ht).trans H.U_le, .inl ?_⟩
    have hg : A.g.val A.u ≤ H.R / 2 := by unfold Point.T at ht; linarith
    refine ((mul_le_mul_of_nonneg_left ?_ A.nonneg).trans (H.large_ratio hl hR hm)).trans H.U_le
    exact (div_le_self (Real.exp_pos _).le (A.g.fast A.hu)).trans (Real.exp_le_exp.mpr hg)
  have ht := L.taylor.resolve_left he
  have hsmall {X : ℝ} (hX : 1 ≤ X) (hw : |A.t| * X ≤ K) (h : H.F ≤ middle X) :
      H.F - K ^ 3 ≤ H.R := by
    linarith [taylor_small hX (zero_le_one.trans H.one_le) A.K_pos.le hw h]
  rcases le_total H.F (middle (A.τ.val A.u)) with hf | hf
  · exact H.core_small hl (hsmall hτ A.width hf)
  have hmajor := major_force (zero_le_one.trans hτ) hf
  have hm := (major_lower hτ).trans hmajor
  refine ⟨H.large_envelope hl hR hm, (min_le_right _ _).trans (by linarith), ?_,
    .inr ⟨H.large_ratio hl hR hm, by linarith, L, he⟩⟩
  intro hη hw
  rcases le_total H.F (middle A.T) with hf | hf
  · exact (H.small_tube (hsmall A.one_le_T hw hf) hη).trans H.factor_le
  · exact (H.large_tube hl hR ((major_lower A.one_le_T).trans
      (major_force (zero_le_one.trans A.one_le_T) hf))).trans H.U_le

/-- The threshold depends only on the request constants, not the ray, the
base point, or the choice of the defect. -/
theorem core (hK : 2 ≤ K) (hN : 2 ≤ N) :
    ∃ T : ℝ, ∀ {S : Set ℝ} (A : Point S K) (H : Weight A N) {M : ℝ},
      T ≤ A.τ.val A.u → H.Valid M → H.Core M := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    ((eventual_loss K N).and (eventual_force (show 1 ≤ K by linarith) N))
  refine ⟨T, fun A H M hτ h => ?_⟩
  obtain ⟨hl,hr⟩ := hT H.F (hτ.trans H.lower)
  rcases h with hj | hL
  · exact H.core_small hl (by rw [hj]; exact sub_le_self _ (by positivity))
  obtain ⟨L⟩ := hL
  obtain ⟨hR,hh⟩ := hr _ _ (by linarith [L.h.large A.u A.hu]) L.upper L.lower (L.exp_bound hN)
  exact H.core_cutoff hl L hR hh

end Weight
end Hilbert16.Defects


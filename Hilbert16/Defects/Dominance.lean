module

public import Hilbert16.Defects.Forms
public import Hilbert16.Flags.UniformRate

@[expose] public section

/-! The fixed flag constants in the leading-term comparison. -/

noncomputable section

namespace Hilbert16.Flags.Layout

open Filter Function Set Topology Asymptotics

variable {α β : Type*} {l : Filter α} {g : Filter β} {f : Frame α} {n : ℕ}
  {i j k r : Fin (n+1)} {M A : ℝ} (L : Layout f l n)

/-- M depends on the flag alone. The required side constant is at least M. -/
structure Fixed (L : Layout f l n) (M : ℝ) : Prop where
  large : 8 ≤ M
  lower : ∀ r, L.dep r → 128 ≤ M * L.coeff r (L.child r)
  upper : ∀ r, L.dep r → 2 * L.coeff r (L.child r) ≤ M
  signed : ∀ r, L.dep r → ∀ k, -2 * L.coeff r k ≤ M * L.coeff r (L.child r)

theorem exists_fixed : ∃ M, L.Fixed M := by
  have hf : ∀ᶠ M : ℝ in atTop, ∀ r, L.dep r →
      128 ≤ M * L.coeff r (L.child r) ∧ 2 * L.coeff r (L.child r) ≤ M ∧
        ∀ k, -2 * L.coeff r k ≤ M * L.coeff r (L.child r) := by
    refine eventually_all.mpr fun r => ?_
    by_cases hr : L.dep r
    · have h := L.coeff_pos hr
      have ht := tendsto_id.atTop_mul_const h
      filter_upwards [ht.eventually_ge_atTop 128, eventually_ge_atTop (2 * L.coeff r (L.child r)),
        eventually_all.mpr fun k => ht.eventually_ge_atTop (-2 * L.coeff r k)] with M h₁ h₂ h₃ _
      exact ⟨h₁,h₂,h₃⟩
    exact Eventually.of_forall fun _ he => (hr he).elim
  obtain ⟨M,h₁,h₂⟩ := ((eventually_ge_atTop 8).and hf).exists
  exact ⟨M,h₁,fun r h => (h₂ r h).1,fun r h => (h₂ r h).2.1,fun r h => (h₂ r h).2.2⟩

variable {L} (H : L.Fixed M) {R : L.Ray g}

include H in
lemma Fixed.pos : 0 < M := by linarith [H.large]

include H in
lemma Fixed.real_bounds [l.NeBot] (hr : L.dep r) :
    ∀ᶠ a in g, R.F r a ≤ M * R.Z (L.child r) a ∧ R.Z (L.child r) a ≤ M * R.F r a := by
  have hc := controls_of_remainder (L.coeff_pos hr) (R.Z_grows _)
    (R.dep_remainder hr (R.grows _).1 (R.grows _).2.1)
  filter_upwards [hc.1] with a ha
  have hp := R.Z_pos (L.child r) a
  refine ⟨ha.2.trans (mul_le_mul_of_nonneg_right (H.upper r hr) hp.le),?_⟩
  linarith [mul_le_mul_of_nonneg_left ha.1 H.pos.le, mul_le_mul_of_nonneg_right (H.lower r hr) hp.le]

include H in
lemma Fixed.real_sum (hr : L.dep r) (hA : M ≤ A) (z : Fin (n+1) → ℝ)
    (hz : ∀ k < L.child r, 0 ≤ z k) (hb : A * (∑ k ∈ Finset.Iio (L.child r), z k) ≤ z (L.child r)) :
    L.coeff r (L.child r) / 2 * z (L.child r) ≤ ∑ k, L.coeff r k * z k := by
  let s := L.child r
  let c := L.coeff r s
  have hc : 0 < c := L.coeff_pos hr
  have he : ∑ k, L.coeff r k * z k =
      (∑ k ∈ Finset.Iio s, L.coeff r k * z k) + c * z s := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ s)]
    congr 1
    symm
    apply Finset.sum_subset
    · intro k hk
      exact Finset.mem_erase.mpr ⟨(Finset.mem_Iio.mp hk).ne, Finset.mem_univ _⟩
    intro k hk hks
    have h : L.coeff r k = 0 := by
      by_contra hh
      exact hks (Finset.mem_Iio.mpr (lt_of_le_of_ne (L.coeff_le_child hh) (Finset.mem_erase.mp hk).1))
    rw [h,zero_mul]
  have hh : -(A*c/2) * (∑ k ∈ Finset.Iio s, z k) ≤ ∑ k ∈ Finset.Iio s, L.coeff r k * z k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right ?_ (hz k (Finset.mem_Iio.mp hk))
    have h : -2 * L.coeff r k ≤ M*c := H.signed r hr k
    linarith [mul_le_mul_of_nonneg_right hA hc.le]
  rw [he]
  change c/2 * z s ≤ _
  change A * _ ≤ z s at hb
  linarith [mul_le_mul_of_nonneg_left hb hc.le]

namespace Ray

variable {w : β → ℝ} {N : ℕ} {U : ℝ}

lemma margin_power [l.NeBot] (R : L.Ray g) (i : Fin (n+1)) (hN : U+1 < (N : ℝ)) :
    ∀ᶠ a in g, R.Z i a / R.F i a ^ N ≤ R.margin i U a := by
  have ht := (R.grows i).1
  filter_upwards [ht.eventually (Defects.rpow_major (4 * (2:ℝ) ^ (U+1)) hN),
    ht.eventually_gt_atTop 0] with a ha hp
  unfold margin
  refine div_le_div_of_nonneg_left (R.Z_pos _ _).le (by positivity) ?_
  rw [Real.mul_rpow two_pos.le hp.le, ← mul_assoc, ← Real.rpow_natCast]
  exact ha

lemma margin_grows [l.NeBot] (R : L.Ray g) (i : Fin (n+1)) (U : ℝ) :
    Tendsto (R.margin i U) g atTop := by
  obtain ⟨N,hN⟩ := exists_nat_gt (U+1)
  refine tendsto_atTop.mpr fun B => ?_
  filter_upwards [R.margin_power i hN,(R.grows i).1.eventually_gt_atTop 0,
    (R.grows i).1.eventually (Defects.poly_exp B N one_pos)] with a h₁ h₂ h₃
  rw [one_mul] at h₃
  exact ((le_div_iff₀ (by positivity)).mpr h₃).trans h₁

variable [l.NeBot] (h : R.Smooth)
include h

/-- On the buffered side one can control all the signed lower terms
at once. A bound for the background affects only the threshold. -/
lemma Smooth.dep_dominant (H : L.Fixed M) (hA : M ≤ A) (hr : L.dep r) (B U : ℝ)
    (hw : Width g w (R.D (L.child r))) (hb : R.Controlled w (L.child r)) :
    ∀ᶠ p in R.sector w (L.child r), ∀ K ∈ Icc 2 U,
      0 ≤ (sample (R.side (L.child r) A K) p).re → -B ≤ (sample (R.B r) p).re →
      16 * Real.cos (R.angle (L.child r) p) * R.Z (L.child r) p.1 ≤ M * (sample (R.P r) p).re := by
  let s := L.child r
  let c := L.coeff r s
  have hc : 0 < c := L.coeff_pos hr
  filter_upwards [h.side_buffer hw hb A U,h.later_nonneg hw hb, h.realZ_bounds hw hb,
    R.sector_fst.eventually ((R.margin_grows s U).eventually_ge_atTop (max 0 (4*B/c)))]
    with p hp hn hh hm K hK hside hbg
  have hd := hp K hK hside
  have hp' : 0 ≤ A * (∑ k ∈ Finset.Iio s, R.realZ k p) :=
    mul_nonneg (H.pos.le.trans hA) (Finset.sum_nonneg fun k hk => hn _ (Finset.mem_Iio.mp hk))
  change A * (∑ k ∈ Finset.Iio s, R.realZ k p) + R.margin s U p.1 ≤ R.realZ s p at hd
  have h₁ : R.margin s U p.1 ≤ R.realZ s p := by linarith
  have h₂ : 0 ≤ R.margin s U p.1 := (le_max_left _ _).trans hm
  have h₃ := (div_le_iff₀ hc).mp ((le_max_right _ _).trans (hm.trans h₁))
  have hs := H.real_sum hr hA (fun k => R.realZ k p) hn ((le_add_of_nonneg_right h₂).trans hd)
  have he : (sample (R.P r) p).re =
      (∑ k, L.coeff r k * R.realZ k p) + (sample (R.B r) p).re := by
    unfold sample
    rw [R.P_dep hr]
    simp [realZ,cZ,sample]
  change c/2 * R.realZ s p ≤ _ at hs
  have hz : c/4 * R.realZ s p ≤ (sample (R.P r) p).re := by linarith
  have h₄ : 128 ≤ M*c := H.lower r hr
  have hh' : R.Z s p.1 / 2 * Real.cos (R.angle s p) ≤ R.realZ s p := hh.1
  change 16 * Real.cos (R.angle s p) * R.Z s p.1 ≤ _
  linarith only [hh',mul_le_mul_of_nonneg_right h₄ (h₂.trans h₁),mul_le_mul_of_nonneg_left hz H.pos.le]

end Ray
end Hilbert16.Flags.Layout


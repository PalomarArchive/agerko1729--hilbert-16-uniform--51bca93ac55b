module

public import Hilbert16.Defects.Dominance

@[expose] public section

/-! Uniform estimates on the first sector of each strip. -/

noncomputable section

namespace Hilbert16.Flags.Layout

open Filter Function Set Topology

variable {α β : Type*} {l : Filter α} {g : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {j k r : Fin (n+1)} {M A U ε : ℝ} {N : ℕ}

/-- Estimates on a single strip. Side estimates hold simultaneously for
all the exponents in the given interval. -/
structure Strip (L : Layout f l n) (M U ε : ℝ) (N : ℕ) (j : Fin (n+1)) (t : ℝ)
    (F D : Fin (n+1) → ℝ) (z : Fin (n+1) → ℂ) (side : Fin (n+1) → ℝ → ℝ) : Prop where
  sector : |(z j).im| ≤ Real.pi/2
  phase : |(z j).im| ≤ 2 * (|t| * D j)
  real_error : |(z j).re - F j| ≤ 1
  phases : ∀ k < j, PhaseComparison (z j).im (z k).im (D j) (D k)
  nest : ∀ k < j, max 1 ε ≤ D k * Real.cos (z k).im
  amplitude : Real.exp (F j) / 2 * Real.cos (z j).im ≤ (Complex.exp (z j)).re ∧
    (Complex.exp (z j)).re ≤ 2 * Real.exp (F j) * Real.cos (z j).im
  upper : ∀ p ∈ Icc 2 U, side j p ≤ (Complex.exp (z j)).re
  lower : ∀ p ∈ Icc 2 U, ε ≤ D j * Real.cos (z j).im → (Complex.exp (z j)).re/2 ≤ side j p
  poly : ∀ p ∈ Icc 2 U, 0 ≤ side j p → 1 ≤ 2 * Real.cos (z j).im * F j ^ N
  leading : ∀ r, L.dep r → L.child r = j → ∀ p ∈ Icc 2 U, 0 ≤ side j p →
    16 * Real.cos (z j).im * Real.exp (F j) ≤ M * (z r).re
  taylor : ∀ r, L.dep r → L.child r = j → F r - (z r).re ≤ F r ^ (9/8:ℝ) * t^2

namespace Ray

variable [l.NeBot] {R : L.Ray g} {w : β → ℝ} (h : R.Smooth)
include h

lemma Smooth.side_poly (hA : 0 ≤ A) (hN : U+1 < (N : ℝ))
    (hw : Width g w (R.D j)) (hb : R.Controlled w j) :
    ∀ᶠ p in R.sector w j, ∀ K ∈ Icc 2 U, (sample (R.side j A K) p).re ≤ R.realZ j p ∧
      (0 ≤ (sample (R.side j A K) p).re → 1 ≤ 2 * Real.cos (R.angle j p) * R.F j p.1 ^ N) := by
  filter_upwards [h.later_sum_nonneg hw hb,h.correction_buffer hw hb U,h.realZ_bounds hw hb,
    R.sector_fst.eventually (R.margin_power j hN),R.sector_fst.eventually
      ((R.grows j).1.eventually_gt_atTop 0)] with p hp hc hr hm hF K hK
  have hh := hc K hK
  have hd : (sample (R.side j A K) p).re + R.margin j U p.1 ≤ R.realZ j p := by
    rw [R.side_re,R.later_re]
    linarith only [mul_nonneg hA hp,hh.2]
  refine ⟨by linarith [hh.1],fun hz => ?_⟩
  have hu := (div_le_iff₀ (pow_pos hF N)).mp
    (hm.trans ((le_add_of_nonneg_left hz).trans (hd.trans hr.2)))
  apply le_of_mul_le_mul_left _ (R.Z_pos j p.1)
  linarith only [hu]

end Ray

variable [l.NeBot] (H : L.Fixed M) {B Y C : ℝ}

include H in
lemma Fixed.forward_strip (hA : M ≤ A) (hN : U+1 < (N : ℝ)) (he : 0 < ε) (j : Fin (n+1)) :
    ∀ᶠ a in l, ∀ b, L.Holo B Y b → ∀ u, -B ≤ u → ∀ t, |t| ≤ C / L.rate a b j u →
    |L.phase a b j u t| ≤ Real.pi/2 → L.Strip M U ε N j t (fun k => L.realPath a b k u)
      (fun k => L.rate a b k u) (fun k => L.path a b k (point u t))
      (fun k p => L.sideRe a b k A p u t) := by
  let R := L.forward B Y
  let w := fun a => C / R.D j a
  have h := L.forward_smooth B Y
  have hw : Width (L.packets B Y) w (R.D j) := h.width C j
  have hb := L.forward_controlled hw
  have h₁ : ∀ᶠ p in R.sector w j, ∀ k < j,
      PhaseComparison (R.angle j p) (R.angle k p) (R.D j p.1) (R.D k p.1) ∧
        max 1 ε ≤ R.D k p.1 * Real.cos (R.angle k p) := by
    refine eventually_all.mpr fun k => ?_
    by_cases hk : k < j
    · exact ((h.relative_phase hk hw hb).and
        ((h.nesting hk hw hb).eventually_ge_atTop _)).mono fun _ hh _ => hh
    exact Eventually.of_forall fun _ hh => (hk hh).elim
  have h₂ : ∀ᶠ p in R.sector w j, ∀ r, L.dep r → L.child r = j →
      (∀ K ∈ Icc 2 U, 0 ≤ (sample (R.side j A K) p).re →
        16 * Real.cos (R.angle j p) * R.Z j p.1 ≤ M * (sample (R.P r) p).re) ∧
      R.F r p.1 - (sample (R.P r) p).re ≤ R.F r p.1 ^ (9/8:ℝ) * p.2^2 := by
    refine eventually_all.mpr fun r => ?_
    by_cases hr : L.dep r ∧ L.child r = j
    · obtain ⟨hr,rfl⟩ := hr
      filter_upwards [h.dep_dominant H hA hr Y U hw hb,(L.forward_taylor hr hw).filter_mono inf_le_left,
        (L.forward_window hw).filter_mono inf_le_left] with p hp ht hz _ _
      have hg := p.1.2.1.2.bounded _ hz r hr
      exact ⟨fun K hK hs => hp K hK hs (neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans hg)),
        by rw [abs_sub_comm] at ht; exact le_of_abs_le ht⟩
    exact Eventually.of_forall fun _ h h' => (hr ⟨h,h'⟩).elim
  have h₃ : ∀ᶠ p in R.sector w j, L.Strip M U ε N j p.2
      (fun k => R.F k p.1) (fun k => R.D k p.1) (fun k => sample (R.P k) p)
      (fun k K => (sample (R.side k A K) p).re) := by
    have hv := (h.angular j hw hb).value
    have hv' := (hv.real_error hw).eventually (Icc_mem_nhds (by norm_num : -(1:ℝ)<0) one_pos)
    filter_upwards [R.in_sector,h₁,h₂,h.realZ_bounds hw hb,h.side_poly (H.pos.le.trans hA) hN hw hb,
      eventually_inf_principal.mp (h.side_inside he hw hb A),
      hv.phase_size.filter_mono inf_le_left,hv'.filter_mono inf_le_left] with p ht hp hd ha hs hl hi hr
    rw [signed_eq_abs hi.1] at hi
    exact ⟨ht,hi.2.2,abs_le.mpr hr,fun k hk => (hp k hk).1,fun k hk => (hp k hk).2,ha,fun K hK => (hs K hK).1,
      fun K hK he => (hl he K hK.1).2,fun K hK => (hs K hK).2,
      fun r hr hh => (hd r hr hh).1,fun r hr hh => (hd r hr hh).2⟩
  exact L.packets_iff.mp (slab_iff.mp (eventually_inf_principal.mp h₃))

end Hilbert16.Flags.Layout


module

public import Hilbert16.Flags.Drifting.Jets
public import Hilbert16.Defects.Along

@[expose] public section

/-! Comparisons throughout each first sector for smooth backgrounds. -/

noncomputable section
open Filter Function Set Topology
namespace Hilbert16.Flags.Layout
open Defects
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {i : Fin (n+1)} {M A U ε : ℝ} {N : ℕ}
variable [l.NeBot] (H : L.Fixed M) {B Y C W T : ℝ}

include H in
lemma Fixed.drift_strip (hC : C ≤ W) (hA : M ≤ A) (hN : U+1 < (N : ℝ)) (he : 0 < ε) (j : Fin (n+1)) :
    ∀ᶠ a in l, ∀ b, L.Drifting a b B W Y → ∀ u, -B ≤ u → ∀ t, |t| ≤ C / L.rate a b j u →
    |L.phase a b j u t| ≤ Real.pi/2 → L.Strip M U ε N j t (fun k => L.realPath a b k u)
      (fun k => L.rate a b k u) (fun k => L.path a b k (point u t))
      (fun k p => L.sideRe a b k A p u t) := by
  let R := L.driftRay B W Y
  let w := fun a => C / R.D j a
  have h := L.drift_smooth B W Y
  have hw : Width (L.driftPackets B W Y) w (R.D j) := h.width C j
  have hc : L.DriftCover w := L.drift_cover hC j
  have hb := hc.controlled j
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
      filter_upwards [h.dep_dominant H hA hr Y U hw hb,(hc.taylor hr hw).filter_mono inf_le_left,
        hc.filter_mono inf_le_left] with p hp ht hz _ _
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
  exact L.driftPackets_iff.mp (slab_iff.mp (eventually_inf_principal.mp h₃))

include H in
theorem Fixed.drift_along (hi : i ≠ 0) (hC : C ≤ W) (hA : M ≤ A) (hN : U+1 < (N : ℝ)) (he : 0 < ε) :
    ∀ᶠ a in l, ∀ b, L.Drifting a b B W Y → L.Along a b M A B C U ε N i T := by
  let R := L.driftRay B W Y
  have hd : ∀ᶠ p in L.driftPackets B W Y, ∀ r, L.dep r →
      R.F r p ≤ M * R.Z (L.child r) p ∧ R.Z (L.child r) p ≤ M * R.F r p := by
    refine eventually_all.mpr fun r => ?_
    by_cases hr : L.dep r
    · exact (H.real_bounds hr).mono fun _ h _ => h
    exact Eventually.of_forall fun _ h => (hr h).elim
  have hg := ((R.grows (prev i)).1.eventually_ge_atTop T).and
    (((R.grows i).2.1 _ (prev_lt hi)).eventually_ge_atTop T)
  have hs := eventually_all.mpr (H.drift_strip (B := B) (Y := Y) hC hA hN he)
  filter_upwards [L.drift_rates B W Y, L.driftPackets_iff.mp ((L.drift_smooth B W Y).adjacent_eight hi), L.driftPackets_iff.mp hd,
    L.driftPackets_iff.mp hg, (L.grows_anchorLog 0).eventually_ge_atTop 1,hs]
    with a ha hb hd hg hf hs b hh
  have h (j) (u) (hu : -B ≤ u) := (ha b hh u hu j).1
  have h' (j k) (hjk : k < j) (u) (hu : -B ≤ u) := (ha b hh u hu j).2 _ hjk
  have E : Track (Ici (-B)) M (L.realPath a b) i := by
    refine ⟨convex_Ici _,hi,by linarith [H.large],h,h',fun u hu => ?_⟩
    refine (hb b hh _ hu).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right H.large ?_) ?_)
    · have hp := (h' _ _ (prev_lt hi) u hu).large
      exact le_trans (by norm_num) hp
    · change 0 ≤ L.rate a b (prev i) u
      linarith [(h (prev i) u hu).large,(h (prev i) u hu).lower]
  refine ⟨E,?_,hg b hh,fun r hr u hu => hd b hh u hu r hr,?_⟩
  · intro u hu
    refine le_trans ?_ (E.le (Fin.zero_le _) hu)
    rw [L.realPath_rule _ (hh.real ((sub_lt_self _ one_pos).trans_le hu))]
    simp only [realRule,L.zero_free,↓reduceIte, slow]
    exact le_mul_of_one_le_left (Real.exp_pos _).le hf
  intro j z hz
  have hp := (E.log j).speed_pos hz.1
  have hsector : |L.phase a b j z.re z.im| ≤ Real.pi/2 := by simpa only [phase,point_re_im] using hz.2.2
  have h₁ := hs j b hh _ hz.1 _ ((le_div_iff₀ hp).mpr hz.2.1) hsector
  simpa only [sideRe,point_re_im] using h₁

end Hilbert16.Flags.Layout

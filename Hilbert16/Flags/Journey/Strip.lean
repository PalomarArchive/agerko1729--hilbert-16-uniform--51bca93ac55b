module

public import Hilbert16.Flags.Journey.Estimates
public import Hilbert16.Defects.Along

@[expose] public section

/-! Defect estimates for tests with variable starting height. -/

noncomputable section
open Function Filter Set Topology Asymptotics Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Horizon
variable {α β γ : Type*} {l : Filter α} [l.NeBot] {s₀ : Filter β} {q : Filter γ}
  {f : Frame α} {n : ℕ} {L : Layout f l n} (E : L.Horizon s₀) {i j r : Fin (n+1)}
  {M A U Y C ε T : ℝ} {N : ℕ}

open Defects

lemma forward_taylor {w : E.Packet M → ℝ} (hr : L.dep r) (hw : Width (E.packets M) w ((E.forward M).D (L.child r))) :
    ∀ᶠ p in slab (E.packets M) w, |(sample ((E.forward M).P r) p).re - (E.forward M).F r p.1|
      ≤ (E.forward M).F r p.1 ^ (9/8:ℝ) * p.2 ^ 2 := by
  let R := E.forward M
  have h := E.forward_smooth M
  refine h.child_taylor hr hw (E.forward_controlled hw) (fun i hi => ?_) ?_
  · exact (R.vertical w).holo_at (B:=fun p => E.B p.1) (Eventually.of_forall fun p => ⟨p.2.1.2,p.2.2.2⟩)
      (hw.zero (h.D_grows _)) hi 2
  refine Eventually.of_forall fun a => ?_
  filter_upwards [Ioo_mem_nhds (by norm_num : -(1:ℝ)<0) one_pos] with v hv
  have hu : point (R.height a) v ∈ window (E.B a.1) := by
    have ht : -E.B a.1 ≤ R.height a := a.2.2.2
    simp only [window,mem_ofPred_eq,point_re,point_im,abs_lt]
    exact ⟨by linarith,hv⟩
  have he := L.path_conj (R.anchor a) (a.2.1.2.symmetric _ hu) r
  change (L.path (R.anchor a) (R.test a) r (point (R.height a) (-v))).re = _
  rw [point_neg]
  exact (congrArg Complex.re he).trans (conj_re _)

variable (H : L.Fixed M)
include H

lemma forward_strip (hA : M ≤ A) (hN : U+1 < (N : ℝ)) (he : 0 < ε) (j : Fin (n+1)) :
    ∀ᶠ x in s₀, let a := E.a x; let B := E.B x; ∀ b, L.Holo B Y b → ∀ u, -B ≤ u → ∀ t, |t| ≤ C / L.rate a b j u →
    |L.phase a b j u t| ≤ Real.pi/2 → L.Strip M U ε N j t (fun k => L.realPath a b k u)
      (fun k => L.rate a b k u) (fun k => L.path a b k (point u t))
      (fun k p => L.sideRe a b k A p u t) := by
  let R := E.forward Y
  let w := fun a => C / R.D j a
  have h := E.forward_smooth Y
  have hw : Width (E.packets Y) w (R.D j) := h.width C j
  have hb := E.forward_controlled hw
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
      filter_upwards [h.dep_dominant H hA hr Y U hw hb,(E.forward_taylor hr hw).filter_mono inf_le_left,
        (E.forward_window hw).filter_mono inf_le_left] with p hp ht hz _ _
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
  exact E.packets_iff.mp (slab_iff.mp (eventually_inf_principal.mp h₃))

theorem along (hi : i ≠ 0) (hA : M ≤ A) (hN : U+1 < (N : ℝ)) (he : 0 < ε) :
    ∀ᶠ x in s₀, let a := E.a x; let B := E.B x; ∀ b, L.Holo B Y b → L.Along a b M A B C U ε N i T := by
  let R := E.forward Y
  have hd : ∀ᶠ p in E.packets Y, ∀ r, L.dep r →
      R.F r p ≤ M * R.Z (L.child r) p ∧ R.Z (L.child r) p ≤ M * R.F r p := by
    refine eventually_all.mpr fun r => ?_
    by_cases hr : L.dep r
    · exact (H.real_bounds hr).mono fun _ h _ => h
    exact Eventually.of_forall fun _ h => (hr h).elim
  have hg := ((R.grows (prev i)).1.eventually_ge_atTop T).and
    (((R.grows i).2.1 _ (prev_lt hi)).eventually_ge_atTop T)
  have hs := eventually_all.mpr (E.forward_strip H (Y := Y) (C := C) hA hN he)
  filter_upwards [E.forward_rates Y, E.forward_adjacent_eight Y hi, E.packets_iff.mp hd,
    E.packets_iff.mp hg, E.far.anchors.mono fun _ h => h.2,hs]
    with x ha hb hd hg hf hs a B b hh
  have h (j) (u) (hu : -B ≤ u) := (ha b hh u hu j).1
  have h' (j k) (hjk : k < j) (u) (hu : -B ≤ u) := (ha b hh u hu j).2 _ hjk
  have E : Track (Ici (-B)) M (L.realPath a b) i := by
    refine ⟨convex_Ici _,hi,by linarith [H.large],h,h',fun u hu => ?_⟩
    refine (hb b hh _ hu).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right H.large ?_) ?_)
    · have hp := (h' _ _ (prev_lt hi) u hu).large
      exact le_trans (by norm_num) hp
    · linarith [(h (prev i) u hu).large,(h (prev i) u hu).lower]
  refine ⟨E,?_,hg b hh,fun r hr u hu => hd b hh u hu r hr,?_⟩
  · intro u hu
    refine le_trans ?_ (E.le (Fin.zero_le _) hu)
    rw [L.realPath_rule _ (hh.real (real_mem_window hu))]
    simp only [realRule,L.zero_free,↓reduceIte, slow]
    exact le_mul_of_one_le_left (Real.exp_pos _).le hf
  intro j z hz
  have hp := (E.log j).speed_pos hz.1
  have hsector : |L.phase a b j z.re z.im| ≤ Real.pi/2 := by simpa only [phase,point_re_im] using hz.2.2
  have h₁ := hs j b hh _ hz.1 _ ((le_div_iff₀ hp).mpr hz.2.1) hsector
  simpa only [sideRe,point_re_im] using h₁

end Hilbert16.Flags.Layout.Horizon

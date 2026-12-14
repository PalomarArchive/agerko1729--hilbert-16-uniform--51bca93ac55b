module

public import Hilbert16.Transfer.Slopes.RaySize

@[expose] public section

/-! The saturation identity controls the speed deficit even
  on a higher, much narrower rim. -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace SmallSlope
variable {r i : Fin (n+1)} {V : L.View bg J r} {I : Type*} {M : Cluster.Letters I}
  {F : Cluster.Family M J} (P : SmallSlope V F)
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}
open Cluster (PhaseLimit)
open Cluster.Residue (Grid)
variable {t : Fin (n+1)}


variable {P} (ht : P.Saturated t) (h : T.Inputs bg J K ord) {O : β → Set ℂ}
include ht h

omit [m.NeBot] in
lemma Saturated.speed : ∀ᶠ x in T.points 0 O, T.speed r x ≤ T.speed t x + 4*T.val P.s x^2 := by
  obtain ⟨W,hW⟩ := h.control
  filter_upwards [T.here _ _,(T.anchor 0 _).eventually hW,(T.val_large P.s 0 _).eventually_ge_atTop (3*W)] with x hx hw hv
  have hu := (T.back _ _).le.trans hx.2
  have hp := ((T.D x.1).gapRate ht.lt).upper_sq hu
  rw [(T.D x.1).rate_eq ht.lt hu] at hp
  change T.speed r x - T.speed t x ≤ (T.val r x - T.val t x)^2 at hp
  have hb (j) (hj : L.dep j) : |(T.b x.1 j x.2.re).re| ≤ W :=
    (Complex.abs_re_le_norm _).trans (hw.bounded _ (real_mem_window hu) j hj)
  have he : T.val r x - T.val t x ≤ 2*T.val P.s x := by
    have he : (∑ j, L.coeff t j * Real.exp (T.val j x)) =
        (∑ j, L.coeff r j * Real.exp (T.val j x)) - ∑ j, L.coeff P.s j * Real.exp (T.val j x) := by
      rw [← ht.split]
      simp [sub_mul,Finset.sum_sub_distrib]
    linarith only [hv,T.val_rewrite hu V.dep,T.val_rewrite hu P.dep,T.val_rewrite hu ht.dep,
      (abs_le.mp (hb _ V.dep)).2,(abs_le.mp (hb _ P.dep)).1,(abs_le.mp (hb _ ht.dep)).1,he]
  linarith only [hp,pow_le_pow_left₀ (sub_nonneg.mpr (T.val_mono hu ht.lt.le)) he 2]

omit [m.NeBot] in
lemma Saturated.floor (hi : i < r) :
    ∀ᶠ x in T.points 0 (T.annulus i), 1 ≤ 20*T.val P.s x^2*T.breadth t x := by
  filter_upwards [T.here _ _,ht.speed h,(T.speed_large t 0 _).eventually_ge_atTop 1,
    (T.val_large P.s 0 _).eventually_ge_atTop 1] with x hx hs hv hw
  have he : (1:ℝ)/4 ≤ |x.2.im| * T.speed r x := hx.1.2 r hi
  have hb : T.speed r x ≤ 5*T.val P.s x^2*T.speed t x := by
    linarith [mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 2) hw) (zero_le_one.trans hv),
      mul_le_mul_of_nonneg_left hv (sq_nonneg (T.val P.s x))]
  rw [T.breadth_eq]
  linarith [mul_le_mul_of_nonneg_left hb (abs_nonneg x.2.im)]

variable {j : Fin (n+1)} (hj : P.s ≤ j) (hd : L.dep j) (hk : L.child j ≤ i) (hi : i < r)
  (hA : 0 < A) (hf : Buffers A (L.coeff j))
include hj hd hk hi hA hf

lemma Saturated.inverse (G : β × ℂ → ℂ) {C : ℝ} (hg : ∀ᶠ x in T.points 0 (T.annulus i), ‖G x‖ ≤ C) :
    PhaseLimit (T.points 0 (T.annulus i)) (T.breadth t) (G/T.Z j) 0 := by
  obtain ⟨W,hW⟩ := h.control
  let u := T.points 0 (T.annulus i)
  have hl := (T.annulus_zone i 0).trans (T.zone_le hk 0)
  have hm (ε : ℝ) (he : 0 < ε) : ∀ᶠ x in u, ‖(G/T.Z j) x‖ ≤ ε ∧ ‖(G/T.Z j) x‖ ≤ ε*T.breadth t x := by
    have ha := T.val_negligible hW hd hA hf 2 (20*C/ε)
    filter_upwards [T.here _ _,hg,ha.filter_mono hl,ht.floor h hi,
      (T.val_large P.s 0 _).eventually_ge_atTop 1,T.breadth_pos hi 0 t] with x hx hg ha hv hw hb
    have hh := T.val_mono ((T.back _ _).le.trans hx.2) hj
    have hc := (norm_nonneg _).trans hg
    rw [div_mul_eq_mul_div,div_le_iff₀ he] at ha
    rw [Pi.div_apply,norm_div,← T.modulus_eq]
    have hz : 0 < T.modulus j x := Real.exp_pos _
    constructor
    · apply (div_le_iff₀ hz).mpr
      linarith [mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) (hw.trans hh)) hc]
    apply (div_le_iff₀ hz).mpr
    have hd := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hw) hh 2) hb.le
    linarith only [hg,mul_le_mul_of_nonneg_left hv hc,mul_le_mul_of_nonneg_left hd hc,mul_le_mul_of_nonneg_right ha hb.le]
  refine PhaseLimit.of_bound (Metric.tendsto_nhds.mpr fun ε he => ?_) (T.breadth_pos hi 0 t) ?_
  · filter_upwards [hm _ (half_pos he)] with x hx
    simpa only [Complex.ofReal_zero,dist_zero_right] using hx.1.trans_lt (half_lt_self he)
  exact fun ε he => (hm ε he).mono fun x hx => (Complex.abs_im_le_norm _).trans hx.2

end SmallSlope
end Hilbert16.Flags.Layout

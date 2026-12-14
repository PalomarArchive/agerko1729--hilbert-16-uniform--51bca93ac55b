module

public import Hilbert16.Flags.DomainBounds

@[expose] public section

/-!
# An interval for perturbing a buffered side

The radius is eight divided by the scale velocity. This interval
has a fixed absolute sign margin at each end, yet stays strictly
between the good contour and the right angle.
-/

open Filter Function Set
open scoped Topology

noncomputable section

namespace Hilbert16.Flags

structure SideInterval (θ F : ℝ → ℝ) (D W : ℝ) : Prop extends SideSegment θ F 2 D 1 where
  velocity : 8 ≤ W
  positive : ∀ t ∈ Icc 0 (goodHeight θ D 1), 32 ≤ F t
  negative : F (rightHeight θ) ≤ -32
  slowest : ∀ t ∈ Icc (goodHeight θ D 1) (2 / D), deriv F t ≤ -W/4
  fastest : ∀ t ∈ Icc 0 (2 / D), ‖deriv F t‖ ≤ 3*W

namespace SideInterval

variable {θ F : ℝ → ℝ} {D W x y : ℝ} (h : SideInterval θ F D W)
include h

theorem good_right : 0 < goodHeight θ D 1 ∧ goodHeight θ D 1 < sideHeight F ∧
    sideHeight F < rightHeight θ ∧ rightHeight θ < 2/D := by
  have hi := h.toSideSegment.interval
  have hs := h.toSideSegment.graph
  rw [min_self] at hi
  exact ⟨hi.1,hs.1.1,hs.1.2,hi.2.2⟩

theorem decrease (hx : goodHeight θ D 1 ≤ x) (hy : y ≤ 2/D) (hle : x ≤ y) :
    W/4*(y-x) ≤ F x - F y ∧ F x - F y ≤ 3*W*(y-x) := by
  have ha : Icc x y ⊆ Icc 0 (2/D) := Icc_subset_Icc (h.good_right.1.le.trans hx) hy
  have hb : Icc x y ⊆ Icc (goodHeight θ D 1) (2/D) := Icc_subset_Icc hx hy
  have hh (t : ℝ) (ht : t ∈ Icc x y) :
      HasDerivAt (fun u => -F u - W/4*u) (-deriv F t - W/4) t := by
    have hd := (h.diff t (ha ht)).hasDerivAt.neg.sub ((hasDerivAt_id t).const_mul (W/4))
    rw [mul_one] at hd
    exact hd
  have hm : MonotoneOn (fun u => -F u - W/4*u) (Icc x y) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (hh t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hh t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [(hh t (interior_subset ht)).deriv]
    linarith only [h.slowest t (hb (interior_subset ht))]
  have hp := hm (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle
  have hu := (convex_Icc x y).norm_image_sub_le_of_norm_deriv_le (fun t ht => h.diff t (ha ht))
    (fun t ht => h.fastest t (ha ht)) (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle)
  rw [Real.norm_of_nonneg (sub_nonneg.mpr hle),norm_sub_rev] at hu
  exact ⟨by linarith only [hp],le_of_abs_le hu⟩

theorem clearance :
    goodHeight θ D 1 < sideHeight F - 8/W ∧ sideHeight F + 8/W < rightHeight θ := by
  have hp := h.good_right
  have hz := h.toSideSegment.graph.2
  have hlo := (h.decrease le_rfl (hp.2.2.1.le.trans hp.2.2.2.le) hp.2.1.le).2
  have hhi := (h.decrease hp.2.1.le hp.2.2.2.le hp.2.2.1.le).2
  have hw : 0 < W := by linarith [h.velocity]
  have h1 : 8/W < sideHeight F - goodHeight θ D 1 := (div_lt_iff₀ hw).mpr (by
    linarith only [hz,hlo,h.positive _ ⟨hp.1.le,le_rfl⟩])
  have h2 : 8/W < rightHeight θ - sideHeight F :=
    (div_lt_iff₀ hw).mpr (by linarith only [hz,hhi,h.negative])
  exact ⟨by linarith,by linarith⟩

theorem below_margin (hx : 0 ≤ x) (hy : x ≤ sideHeight F - 8/W) : 2 ≤ F x := by
  rcases le_total x (goodHeight θ D 1) with hh | hh
  · exact (by norm_num : (2:ℝ) ≤ 32).trans (h.positive x ⟨hx,hh⟩)
  have hw : 0 < W := by linarith [h.velocity]
  have hl : x ≤ sideHeight F := hy.trans (sub_le_self _ (by positivity))
  have hm := (h.decrease hh (h.good_right.2.2.1.le.trans h.good_right.2.2.2.le) hl).1
  have he := (div_le_iff₀ hw).mp (show 8/W ≤ sideHeight F-x by linarith)
  linarith only [he,hm,h.toSideSegment.graph.2]

theorem above_margin (hx : sideHeight F + 8/W ≤ x) (hy : x ≤ 2/D) : F x ≤ -2 := by
  have hw : 0 < W := by linarith [h.velocity]
  have hl : sideHeight F ≤ x := (le_add_of_nonneg_right (by positivity : 0 ≤ 8/W)).trans hx
  have hm := (h.decrease h.good_right.2.1.le hy hl).1
  have he := (div_le_iff₀ hw).mp (show 8/W ≤ x-sideHeight F by linarith)
  linarith only [he,hm,h.toSideSegment.graph.2]

end SideInterval

namespace Layout.Ray

variable {α β : Type*} {l : Filter α} [l.NeBot] {f : Frame α} {n : ℕ} {L : Layout f l n}
  {g : Filter β} {R : L.Ray g} {i : Fin (n+1)}

theorem side_margin_grows (R : L.Ray g) (i : Fin (n+1)) (U : ℝ) :
    Tendsto (R.margin i U) g atTop := by
  have he := (tendsto_exp_div_rpow_atTop (U+1)).comp (R.grows i).1
  have hh := he.atTop_div_const (by positivity : 0 < (4:ℝ)*2^(U+1))
  refine hh.congr' ?_
  filter_upwards [(R.grows i).1.eventually_ge_atTop 0] with a ha
  simp only [margin,comp_apply,Z,Real.mul_rpow two_pos.le ha,div_div]
  ring

theorem Smooth.side_interval (h : R.Smooth) (hb : R.Controlled (R.strip i 2) i)
    {A : ℝ} (ha : 0 ≤ A) (U : ℝ) :
    ∀ᶠ a in g, ∀ K ∈ Icc 2 U, SideInterval (R.phaseFn i a) (R.profile i A K a) (R.D i a) (R.W i a) := by
  have hc : Real.pi/2 < 2 := by linarith [Real.pi_lt_four]
  have hw := h.width 2 i
  have hseg := h.side_segment hc hb one_pos ha U
  have hs := slab_iff.mp (h.side_slope_bounds hw hb A U)
  have hr := slab_iff.mp (eventually_inf_principal.mp (h.side_right hw hb ha U))
  have hi := slab_iff.mp (eventually_inf_principal.mp (eventually_inf_principal.mp
    ((h.side_inside one_pos hw hb A).and (h.inside_lower hw hb))))
  filter_upwards [hseg,hs,hr,hi,(h.rates i).W_grows.eventually_ge_atTop 8,
    (R.side_margin_grows i U).eventually_ge_atTop 32,(h.V_grows i).eventually_ge_atTop 128]
    with a hseg hs hr hi hW hm hV K hk
  have ht := hseg K hk
  have he := goodAngle_mem ht.epsilon ht.large
  have hg := goodAngle_bounds ht.epsilon ht.large
  have hw : ∀ t ∈ Icc 0 (2/R.D i a), |t| ≤ 2/R.D i a :=
    fun _ ht => (abs_of_nonneg ht.1).trans_le ht.2
  have hd : ∀ t ∈ Icc 0 (2/R.D i a), deriv (R.profile i A K a) t = (slope (R.side i A K) (a,t)).re :=
    fun t ht => (Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ (hs _ (hw t ht) K hk).1.hasDerivAt).deriv
  refine ⟨ht,hW,?_,?_,?_,?_⟩
  · intro t hh
    have hh' : t ∈ Icc 0 (2/R.D i a) := ⟨hh.1,hh.2.trans (ht.turn.hit_mem he).2⟩
    have hlo := ht.turn.angle_nonneg hh'
    have hhi := (ht.turn.compare he hh').1.mpr hh.2
    have hcos := Real.cos_le_cos_of_nonneg_of_le_pi hlo
      (he.2.trans (half_le_self Real.pi_pos.le)) hhi
    have hi := hi _ (hw _ hh') ((abs_of_nonneg hlo).trans_le (hhi.trans he.2))
      (hg.2.2.symm.trans_le (mul_le_mul_of_nonneg_left hcos ht.turn.rate.le))
    have hh : 1/2*R.V i a ≤ R.realZ i (a,t) := hi.2
    exact le_trans (by linarith : 32 ≤ R.realZ i (a,t)/2) (hi.1 K hk.1).2
  · have hh := ht.turn.hit_mem rightAngle_mem
    have he : |R.phaseFn i a (rightHeight (R.phaseFn i a))| = Real.pi/2 := by
      rw [rightHeight,(ht.turn.hit rightAngle_mem).2,abs_of_pos (half_pos Real.pi_pos)]
    exact (hr _ (hw _ hh) he.le he K hk).1.trans (neg_le_neg hm)
  · intro t hh
    have hh' : t ∈ Icc 0 (2/R.D i a) := ⟨ht.interval.1.le.trans hh.1,hh.2⟩
    have hlo := ht.turn.mono.monotoneOn (ht.turn.hit_mem he) hh' hh.1
    rw [(ht.turn.hit he).2] at hlo
    have hhi := ht.turn.mono.monotoneOn hh' ⟨hh'.1.trans hh'.2,le_rfl⟩ hh.2
    have hmax := ht.turn.end_upper
    rw [min_self] at hmax
    rw [hd _ hh']
    exact (hs _ (hw _ hh') K hk).2.2 (hg.1.trans hlo) (hhi.trans hmax)
  · intro t hh
    rw [hd _ hh]
    exact (Complex.abs_re_le_norm _).trans (hs _ (hw _ hh) K hk).2.1

end Layout.Ray
end Hilbert16.Flags

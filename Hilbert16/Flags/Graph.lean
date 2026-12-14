module

public import Hilbert16.Flags.Segment

@[expose] public section

/-! # Contour and side graphs along the saturated path -/

open Filter Set Function Complex
open scoped Topology

noncomputable section

namespace Hilbert16.Flags

variable {α β : Type*} {g : Filter β} {w x d : β → ℝ} {F : VPath β}

theorem slab_graph {v : β → ℝ} (h : ∀ᶠ a in g, |v a| ≤ w a) :
    Tendsto (fun a => (a,v a)) g (slab g w) := by
  intro s hs
  exact ((slab_iff.mp hs).and h).mono fun _ ha => ha.1 _ ha.2

theorem Vertical.angle_error (h : Vertical g w F x d) (hw : Width g w d) :
    Tendsto (fun p => (sample F p).im - p.2*d p.1) (slab g w) (𝓝 0) := by
  have hh := continuous_im.continuousAt.tendsto.comp (h.absolute_error hw)
  simpa [comp_def, base, offset] using hh

theorem Vertical.angle_at (h : Vertical g w F x d) (hw : Width g w d) (C : ℝ)
    (hc : ∀ᶠ a in g, |C / d a| ≤ w a) :
    Tendsto (fun a => (F a (C / d a)).im) g (𝓝 C) := by
  have hh := ((h.angle_error hw).comp (slab_graph hc)).add_const C
  rw [zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [h.pos] with a ha
  simp only [comp_apply, sample, div_mul_cancel₀ _ ha.ne', sub_add_cancel]

theorem Vertical.turns {C : ℝ} (h : Vertical g (fun a => C/d a) F x d)
    (hw : Width g (fun a => C/d a) d) (hc : Real.pi/2 < C) :
    ∀ᶠ a in g, Turning (fun t => (F a t).im) C (d a) := by
  have hl : Real.pi/2 < min C 2 := lt_min hc (by linarith [Real.pi_lt_four])
  have hu : min C 2 < 3*Real.pi/4 := (min_le_right ..).trans_lt (by linarith [Real.pi_gt_three])
  have hh : ∀ᶠ a in g, |min C 2 / d a| ≤ C / d a := by
    filter_upwards [h.pos] with a ha
    rw [abs_of_pos (div_pos ((half_pos Real.pi_pos).trans hl) ha)]
    exact div_le_div_of_nonneg_right (min_le_left ..) ha.le
  have he := (h.angle_at hw (min C 2) hh).eventually (Ioo_mem_nhds hl hu)
  filter_upwards [he, h.center, h.pos, slab_iff.mp h.diff, slab_iff.mp h.slope_bounds]
    with a he h0 hd hf hs
  have hder : ∀ t ∈ Icc 0 (C/d a), HasDerivAt (fun t => (F a t).im) (slope F (a,t)).im t :=
    fun t ht => imCLM.hasFDerivAt.comp_hasDerivAt t
      (hf _ (by rw [abs_of_nonneg ht.1]; exact ht.2)).hasDerivAt
  refine ⟨hc,hd,by simp [h0],fun t ht => (hder t ht).differentiableAt,?_,he.1,he.2.le⟩
  intro t ht
  rw [(hder t ht).deriv]
  exact (hs t (by rw [abs_of_nonneg ht.1]; exact ht.2)).1

namespace Layout.Ray

variable {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {i : Fin (n+1)} {ε A U C : ℝ} (R : L.Ray g)

abbrev strip (i : Fin (n+1)) (C : ℝ) (a : β) := C/R.D i a

abbrev phaseFn (i : Fin (n+1)) (a : β) (v : ℝ) := (R.P i a v).im

abbrev profile (i : Fin (n+1)) (A K : ℝ) (a : β) (v : ℝ) := (R.side i A K a v).re

abbrev good (i : Fin (n+1)) (ε : ℝ) (a : β) := goodHeight (R.phaseFn i a) (R.D i a) ε

abbrev right (i : Fin (n+1)) (a : β) := rightHeight (R.phaseFn i a)

abbrev boundary (i : Fin (n+1)) (A K : ℝ) (a : β) := sideHeight (R.profile i A K a)

variable {R}

namespace Smooth

variable [l.NeBot] (h : R.Smooth)
include h

theorem turning (hc : Real.pi/2 < C) (hb : R.Controlled (R.strip i C) i) :
    ∀ᶠ a in g, Turning (R.phaseFn i a) C (R.D i a) :=
  (h.angular i (h.width C i) hb).value.turns (h.width C i) hc

/-- The signs and crossing heights of Proposition 4.23(i) hold
simultaneously for all exponents in the chosen finite range. -/
theorem side_segment (hc : Real.pi/2 < C) (hb : R.Controlled (R.strip i C) i)
    (he : 0 < ε) (ha : 0 ≤ A) (U : ℝ) :
    ∀ᶠ a in g, ∀ K ∈ Icc 2 U, SideSegment (R.phaseFn i a) (R.profile i A K a) C (R.D i a) ε := by
  have hw := h.width C i
  have hs := slab_iff.mp (h.side_slope_bounds hw hb A U)
  have hr := slab_iff.mp (eventually_inf_principal.mp (h.side_right hw hb ha U))
  have hi := slab_iff.mp (eventually_inf_principal.mp
    (eventually_inf_principal.mp (h.side_inside he hw hb A)))
  filter_upwards [h.turning hc hb, (h.D_grows i).eventually_ge_atTop (4*ε),
    (h.rates i).W_grows.eventually_gt_atTop 0, hs,hr,hi] with a ht hd hW hs hr hi K hk
  have hg := goodAngle_bounds he hd
  have hw' : ∀ t ∈ Icc 0 (C/R.D i a), |t| ≤ C/R.D i a :=
    fun t h => by rw [abs_of_nonneg h.1]; exact h.2
  have hf : ∀ t ∈ Icc 0 (C/R.D i a), HasDerivAt (R.profile i A K a) (slope (R.side i A K) (a,t)).re t :=
    fun t h => reCLM.hasFDerivAt.comp_hasDerivAt _ (hs _ (hw' _ h) K hk).1.hasDerivAt
  refine ⟨ht,he,hd,fun t h => (hf t h).differentiableAt,?_,?_,?_⟩
  · intro t hm hle
    have hn := ht.angle_nonneg hm
    have hsector : |R.phaseFn i a t| ≤ Real.pi/2 := by
      rw [abs_of_nonneg hn]; exact hle.trans hg.2.1.le
    have hcos := Real.cos_le_cos_of_nonneg_of_le_pi hn (hg.2.1.le.trans
      (half_le_self Real.pi_pos.le)) hle
    have hin := hg.2.2.symm.trans_le (mul_le_mul_of_nonneg_left hcos ht.rate.le)
    obtain ⟨hl,hu⟩ := hi _ (hw' _ hm) hsector hin K hk.1
    exact hl.trans_le hu
  · intro t hm he
    have hr' : |R.angle i (a,t)| = Real.pi/2 := by
      change |R.phaseFn i a t| = _
      rw [he, abs_of_pos (half_pos Real.pi_pos)]
    obtain ⟨hl,hu⟩ := hr t (hw' _ hm) hr'.le hr' K hk
    exact hl.trans_lt hu
  · intro t hm hlo hhi
    rw [(hf t hm).deriv]
    exact ((hs _ (hw' _ hm) K hk).2.2 hlo hhi).trans_lt (by linarith)

theorem crossing_height {y : β → ℝ} {Y : ℝ} (hc : Real.pi/2 < C)
    (hb : R.Controlled (R.strip i C) i) (hy : ∀ᶠ a in g, y a ∈ Ioc 0 (Real.pi/2))
    (he : Tendsto y g (𝓝 Y)) :
    Tendsto (fun a => crossing (R.phaseFn i a) (y a)*R.D i a) g (𝓝 Y) := by
  let v := fun a => crossing (R.phaseFn i a) (y a)
  have hh : ∀ᶠ a in g, |v a| ≤ R.strip i C a ∧ R.phaseFn i a (v a) = y a := by
    filter_upwards [h.turning hc hb, hy] with a ht hy
    have hv := ht.hit_mem hy
    exact ⟨(abs_of_nonneg hv.1).trans_le hv.2,(ht.hit hy).2⟩
  have hw := h.width C i
  have hv := (h.angular _ hw hb).value.angle_error hw
  have ha := he.sub (hv.comp (slab_graph (hh.mono fun _ h => h.1)))
  rw [sub_zero] at ha
  refine ha.congr' ?_
  filter_upwards [hh] with a ha
  change y a - (R.phaseFn i a (v a) - v a*R.D i a) = v a*R.D i a
  rw [ha.2,sub_sub_cancel]

theorem right_height (hc : Real.pi/2 < C) (hb : R.Controlled (R.strip i C) i) :
    Tendsto (fun a => R.right i a * R.D i a) g (𝓝 (Real.pi/2)) :=
  h.crossing_height hc hb (Eventually.of_forall fun _ => rightAngle_mem) tendsto_const_nhds

theorem good_height (hc : Real.pi/2 < C) (hb : R.Controlled (R.strip i C) i) (he : 0 < ε) :
    Tendsto (fun a => R.good i ε a * R.D i a) g (𝓝 (Real.pi/2)) := by
  refine h.crossing_height hc hb (((h.D_grows i).eventually_ge_atTop (4*ε)).mono
    fun _ hd => goodAngle_mem he hd) ?_
  have hh := Real.continuous_arccos.continuousAt.tendsto.comp
    (tendsto_const_nhds.div_atTop (h.D_grows i) (a := ε))
  rwa [Real.arccos_zero] at hh

theorem side_height (hc : Real.pi/2 < C) (hb : R.Controlled (R.strip i C) i) (ha : 0 ≤ A)
    {K : β → ℝ} (hk : ∀ᶠ a in g, K a ∈ Icc 2 U) :
    Tendsto (fun a => R.boundary i A (K a) a * R.D i a) g (𝓝 (Real.pi/2)) := by
  have hs := h.side_segment hc hb one_pos ha U
  refine (h.good_height hc hb one_pos).squeeze' (h.right_height hc hb) ?_ ?_
  · filter_upwards [hs,hk] with a hs hk
    exact mul_le_mul_of_nonneg_right (hs _ hk).graph.1.1.le (hs _ hk).turn.rate.le
  · filter_upwards [hs,hk] with a hs hk
    exact mul_le_mul_of_nonneg_right (hs _ hk).graph.1.2.le (hs _ hk).turn.rate.le

end Smooth
end Layout.Ray
end Hilbert16.Flags

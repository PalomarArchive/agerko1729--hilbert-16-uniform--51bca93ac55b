module

public import Hilbert16.Flags.Rates

@[expose] public section

/-!
# Relative estimates on vertical segments

Using the derivative of a gap directly avoids dividing by the
difference of two nearly equal rates in error estimates. On a
vertical segment the mean value inequality converts relative errors
in this derivative into relative errors in the phase.
-/

open Filter Asymptotics Function Set Complex
open scoped Topology

noncomputable section

namespace Hilbert16.Flags

variable {β : Type*} {g : Filter β} {w : β → ℝ}

def slab (g : Filter β) (w : β → ℝ) : Filter (β × ℝ) :=
  comap Prod.fst g ⊓ 𝓟 {p | |p.2| ≤ w p.1}

theorem slab_iff {P : β × ℝ → Prop} :
    (∀ᶠ p in slab g w, P p) ↔ ∀ᶠ a in g, ∀ v : ℝ, |v| ≤ w a → P (a,v) := by
  rw [slab, eventually_inf_principal, eventually_comap]
  constructor
  · exact fun h => h.mono (fun a ha v hv => ha (a,v) rfl hv)
  · intro h
    filter_upwards [h] with a ha
    rintro ⟨a',v⟩ rfl hv
    exact ha v hv

theorem slab_fst : Tendsto Prod.fst (slab g w) g :=
  map_le_iff_le_comap.mpr inf_le_left

theorem slab_width : ∀ᶠ p in slab g w, |p.2| ≤ w p.1 :=
  slab_iff.mpr (Eventually.of_forall fun _ _ h => h)

def point (u v : ℝ) : ℂ := u + v * I

@[simp] theorem point_zero (u : ℝ) : point u 0 = u := by simp [point]

theorem point_deriv (u v : ℝ) : HasDerivAt (point u) I v := by
  have h := ((hasDerivAt_id v).smul_const I).const_add (u : ℂ)
  simp only [id_eq, one_smul, real_smul] at h
  exact h

/-- A complex-valued path sampled at a real height and a vertical displacement. -/
abbrev VPath (β : Type*) := β → ℝ → ℂ

def sample (F : VPath β) (p : β × ℝ) := F p.1 p.2

def slope (F : VPath β) (p : β × ℝ) := deriv (F p.1) p.2

def base (x : β → ℝ) (p : β × ℝ) : ℂ := x p.1

def offset (d : β → ℝ) (p : β × ℝ) : ℂ := p.2 * base d p

/-- Uniform control of a vertical derivative relative to a real
rate. The phase displacement is recovered by integration. -/
structure Vertical (g : Filter β) (w : β → ℝ) (F : VPath β) (x d : β → ℝ) : Prop where
  center : ∀ᶠ a in g, F a 0 = x a
  diff : ∀ᶠ p in slab g w, DifferentiableAt ℝ (F p.1) p.2
  pos : ∀ᶠ a in g, 0 < d a
  error : (slope F - I • base d) =o[slab g w] base d

namespace Vertical

variable {F G : VPath β} {x y d e : β → ℝ}

theorem normalized (h : Vertical g w F x d) :
    Tendsto (fun p => slope F p / base d p) (slab g w) (𝓝 I) := by
  have hh := h.error.tendsto_div_nhds_zero.add_const I
  rw [zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [slab_fst.eventually h.pos] with p hp
  have he : base d p ≠ 0 := ofReal_ne_zero.mpr hp.ne'
  simp [sub_div, he]

theorem of_normalized (hc : ∀ᶠ a in g, F a 0 = x a)
    (hd : ∀ᶠ p in slab g w, DifferentiableAt ℝ (F p.1) p.2) (hp : ∀ᶠ a in g, 0 < d a)
    (he : Tendsto (fun p => slope F p / base d p) (slab g w) (𝓝 I)) :
    Vertical g w F x d := by
  have hn : ∀ᶠ p in slab g w, base d p ≠ 0 :=
    (slab_fst.eventually hp).mono fun _ h => ofReal_ne_zero.mpr h.ne'
  refine ⟨hc, hd, hp, isLittleO_of_tendsto' (hn.mono fun _ h h' => (h h').elim) ?_⟩
  have hh := he.sub_const I
  rw [sub_self] at hh
  refine hh.congr' ?_
  filter_upwards [hn] with p hp
  simp [sub_div, hp]

/-- The complex displacement differs from the vertical linearization
by little-o of the size of that linearization, also at zero height. -/
theorem displacement (h : Vertical g w F x d) :
    (sample F - base x - I • offset d) =o[slab g w] offset d := by
  refine isLittleO_iff.mpr fun c hc => slab_iff.mpr ?_
  filter_upwards [h.center, slab_iff.mp h.diff, slab_iff.mp (h.error.bound hc)] with a ha hd he v hv
  let P := fun t : ℝ => F a t - t • (I * (d a : ℂ))
  have hh : ∀ t ∈ Icc (-w a) (w a), HasDerivAt P (slope F (a,t) - I * (d a : ℂ)) t := by
    intro t ht
    have h' := (hd t (abs_le.mpr ht)).hasDerivAt.sub ((hasDerivAt_id t).smul_const (I * (d a : ℂ)))
    rw [one_smul] at h'
    exact h'
  have hw : 0 ≤ w a := (abs_nonneg _).trans hv
  have hbound : ∀ t ∈ Icc (-w a) (w a), ‖deriv P t‖ ≤ c * ‖(d a : ℂ)‖ := by
    intro t ht
    rw [(hh _ ht).deriv]
    exact he t (abs_le.mpr ht)
  have hle := (convex_Icc (-w a) (w a)).norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (hh _ ht).differentiableAt) hbound
    (show (0 : ℝ) ∈ Icc _ _ from ⟨neg_nonpos.mpr hw, hw⟩) (abs_le.mp hv)
  change ‖F a v - (x a : ℂ) - I * ((v : ℂ) * (d a : ℂ))‖ ≤ c * ‖(v : ℂ) * (d a : ℂ)‖
  simp only [P, ha, sub_zero, real_smul, ofReal_zero, zero_mul, norm_mul, norm_real] at hle ⊢
  rw [sub_right_comm, mul_left_comm I]
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hle

theorem offset_bound (d : β → ℝ) :
    offset d =O[slab g w] ((w * d) ∘ Prod.fst) := by
  refine IsBigO.of_bound' ?_
  filter_upwards [slab_width] with p hp
  simp only [offset, base, comp_apply, Pi.mul_apply, norm_mul, norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hp.trans (le_abs_self _)) (abs_nonneg _)

theorem absolute_error (h : Vertical g w F x d) (hb : (w * d) =O[g] fun _ => (1 : ℝ)) :
    Tendsto (sample F - base x - I • offset d) (slab g w) (𝓝 0) := by
  have he := (h.displacement.trans_isBigO (offset_bound d)).trans_isBigO (hb.comp_tendsto slab_fst)
  exact (isLittleO_one_iff ℝ).mp he

theorem real_error (h : Vertical g w F x d) (hb : (w * d) =O[g] fun _ => (1 : ℝ)) :
    Tendsto (fun p => (sample F p).re - x p.1) (slab g w) (𝓝 0) := by
  have hh := continuous_re.continuousAt.tendsto.comp (h.absolute_error hb)
  simpa [comp_def, base, offset] using hh

theorem small_displacement (h : Vertical g w F x d) (hb : Tendsto (w * d) g (𝓝 0)) :
    Tendsto (sample F - base x) (slab g w) (𝓝 0) := by
  have he := h.absolute_error (isBigO_const_of_tendsto hb one_ne_zero)
  have ht : Tendsto (offset d) (slab g w) (𝓝 0) :=
    (offset_bound d).trans_tendsto (hb.comp slab_fst)
  have hh := he.add (ht.const_mul I)
  simp only [mul_zero, add_zero, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_add_cancel] at hh
  exact hh

theorem base_bigO (h : x =O[g] y) : base x =O[slab g w] base y := by
  obtain ⟨c,hc⟩ := h.bound
  exact IsBigO.of_bound c ((slab_fst.eventually hc).mono fun _ he => by simpa [base] using he)

theorem base_littleO (h : x =o[g] y) : base x =o[slab g w] base y := by
  refine isLittleO_iff.mpr fun c hc => ?_
  exact (slab_fst.eventually (h.bound hc)).mono fun _ he => by simpa [base] using he

theorem congr (h : Vertical g w F x d) (hf : F =ᶠ[g] G) (hx : x =ᶠ[g] y) (hd : d =ᶠ[g] e) :
    Vertical g w G y e := by
  refine ⟨?_, ?_, ?_, h.error.congr' ?_ ?_⟩
  · filter_upwards [hf, hx, h.center] with a ha hb hc
    rwa [← ha, ← hb]
  · filter_upwards [slab_fst.eventually hf, h.diff] with p hp he
    rwa [← hp]
  · filter_upwards [hd, h.pos] with a ha hb; rwa [← ha]
  · filter_upwards [slab_fst.eventually hf, slab_fst.eventually hd] with p hp he
    simp only [Pi.sub_apply, Pi.smul_apply, base, slope, hp, he]
  · filter_upwards [slab_fst.eventually hd] with p hp
    simp only [base, hp]

theorem slope_bigO (h : Vertical g w F x d) : slope F =O[slab g w] base d := by
  have he := h.error.isBigO.add ((isBigO_refl (base d) (slab g w)).const_smul_left I)
  simpa only [Pi.sub_apply, sub_add_cancel] using he

theorem add (h : Vertical g w F x d) (h' : Vertical g w G y e) :
    Vertical g w (F+G) (x+y) (d+e) := by
  have hd : d =O[g] (d+e) ∧ e =O[g] (d+e) := by
    constructor <;> refine IsBigO.of_bound' ?_ <;>
      filter_upwards [h.pos, h'.pos] with a h1 h2 <;>
      simp only [Pi.add_apply, Real.norm_of_nonneg h1.le, Real.norm_of_nonneg h2.le,
        Real.norm_of_nonneg (add_pos h1 h2).le] <;> linarith
  have he := (h.error.trans_isBigO (base_bigO hd.1)).add (h'.error.trans_isBigO (base_bigO hd.2))
  refine ⟨?_, (h.diff.and h'.diff).mono fun _ h => h.1.add h.2,
    (h.pos.and h'.pos).mono fun _ h => add_pos h.1 h.2, he.congr' ?_ .rfl⟩
  · filter_upwards [h.center, h'.center] with a h1 h2; simp [h1, h2]
  · filter_upwards [h.diff, h'.diff] with p hp hp'
    simp only [slope, base, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      ofReal_add, deriv_add hp hp']
    ring

theorem exp_ratio (h : Vertical g w F x d) (hb : Tendsto (w*d) g (𝓝 0)) :
    Tendsto (fun p => Complex.exp (sample F p) / (Real.exp (x p.1) : ℂ)) (slab g w) (𝓝 1) := by
  have he := Complex.continuous_exp.continuousAt.tendsto.comp (h.small_displacement hb)
  simpa only [comp_def, Pi.sub_apply, Complex.exp_sub, base, Complex.ofReal_exp, Complex.exp_zero]
    using he

theorem exp_norm_ratio (h : Vertical g w F x d) (hb : (w*d) =O[g] fun _ => (1:ℝ)) :
    Tendsto (fun p => ‖Complex.exp (sample F p)‖ / Real.exp (x p.1)) (slab g w) (𝓝 1) := by
  have he := Real.continuous_exp.continuousAt.tendsto.comp (h.real_error hb)
  simpa only [comp_def, Real.exp_sub, Complex.norm_exp, Real.exp_zero] using he

theorem exp (h : Vertical g w F x d) (hb : Tendsto (w*d) g (𝓝 0)) :
    Vertical g w (fun a t => Complex.exp (F a t)) (Real.exp ∘ x) ((Real.exp ∘ x)*d) := by
  refine of_normalized ?_ (h.diff.mono fun _ h => h.hasDerivAt.cexp.differentiableAt)
    (h.pos.mono fun _ h => mul_pos (Real.exp_pos _) h) ?_
  · filter_upwards [h.center] with a ha
    simp [ha]
  have he := (h.exp_ratio hb).mul h.normalized
  rw [one_mul] at he
  refine he.congr' ?_
  filter_upwards [h.diff] with p hp
  simp only [slope, base, Pi.mul_apply, comp_apply, sample, ofReal_mul,
    hp.hasDerivAt.cexp.deriv, div_mul_div_comm]

theorem mul_real (h : Vertical g w F x d) {c : β → ℝ} (hc : ∀ᶠ a in g, 0 < c a) :
    Vertical g w (fun a v => c a * F a v) (c*x) (c*d) := by
  refine of_normalized ?_ (h.diff.mono fun _ h => (h.hasDerivAt.const_mul _).differentiableAt)
    ((hc.and h.pos).mono fun _ h => mul_pos h.1 h.2) (h.normalized.congr' ?_)
  · filter_upwards [h.center] with a ha
    simp [ha]
  · filter_upwards [slab_fst.eventually hc, h.diff] with p hc hp
    simp only [slope, base, Pi.mul_apply, ofReal_mul, (hp.hasDerivAt.const_mul _).deriv]
    rw [mul_div_mul_left _ _ (ofReal_ne_zero.mpr hc.ne')]

end Vertical
end Hilbert16.Flags

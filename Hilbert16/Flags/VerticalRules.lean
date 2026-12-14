module

public import Hilbert16.Flags.Vertical

@[expose] public section

/-! # Calculus of relative vertical errors -/

open Filter Asymptotics Function Set Complex
open scoped Topology

noncomputable section

namespace Hilbert16.Flags

variable {β : Type*} {g : Filter β} {w x y d e : β → ℝ}

/-- The angular range times the given rate is bounded. -/
def Width (g : Filter β) (w d : β → ℝ) : Prop := (w*d) =O[g] fun _ => (1 : ℝ)

theorem Width.mono (h : Width g w d) (hd : e =O[g] d) : Width g w e :=
  ((isBigO_refl w g).mul hd).trans h

theorem Width.small (h : Width g w d) (hd : e =o[g] d) : Tendsto (w*e) g (𝓝 0) :=
  (isLittleO_one_iff ℝ).mp (((isBigO_refl w g).mul_isLittleO hd).trans_isBigO h)

theorem Width.zero (h : Width g w d) (hd : Tendsto d g atTop) : Tendsto w g (𝓝 0) := by
  have hh := h.small ((isLittleO_const_id_atTop (1:ℝ)).comp_tendsto hd)
  exact hh.congr (fun _ => mul_one _)

theorem width_of_small (h : Tendsto (w*d) g (𝓝 0)) : Width g w d :=
  isBigO_const_of_tendsto h one_ne_zero

theorem littleO_mul_grows (d : β → ℝ) (hx : Tendsto x g atTop) : d =o[g] (x * d) :=
  (((isLittleO_const_id_atTop (1 : ℝ)).comp_tendsto hx).mul_isBigO
    (isBigO_refl d g)).congr_left fun _ => one_mul _

namespace Vertical

variable {F G : VPath β}

theorem sub (h : Vertical g w F x d) (h' : Vertical g w G y e)
    (hp : ∀ᶠ a in g, 0 < d a - e a) (hd : d =O[g] (d-e)) (he : e =O[g] (d-e)) :
    Vertical g w (F-G) (x-y) (d-e) := by
  have hh := (h.error.trans_isBigO (base_bigO hd)).sub (h'.error.trans_isBigO (base_bigO he))
  refine ⟨?_, (h.diff.and h'.diff).mono fun _ h => h.1.sub h.2, hp, hh.congr' ?_ .rfl⟩
  · filter_upwards [h.center, h'.center] with a h1 h2; simp [h1, h2]
  · filter_upwards [h.diff, h'.diff] with p hp hp'
    simp only [slope, base, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      ofReal_sub, deriv_sub hp hp']
    ring

theorem sub_lower_order (h : Vertical g w F x d) (h' : Vertical g w G y e)
    (hd : Tendsto d g atTop) (he : e =o[g] d) : Vertical g w (F-G) (x-y) (d-e) := by
  have hh : ((d-e) - (1:ℝ) • d) =o[g] d := by
    rw [one_smul, sub_sub_cancel_left]
    exact he.neg_left
  have hb := (controls_of_remainder one_pos hd hh).2
  exact h.sub h' ((grows_sub_of_littleO hd he).eventually_gt_atTop 0) hb (he.isBigO.trans hb)

theorem squared (h : Vertical g w F x d) (hx : Tendsto x g atTop)
    (hs : Tendsto (w*d) g (𝓝 0)) :
    Vertical g w (fun a t => (F a t)^2) (square x) (fun a => 2 * x a * d a) := by
  have hx' := hx.eventually_gt_atTop 0
  refine of_normalized ?_ (h.diff.mono fun _ h => h.pow 2)
    ((hx'.and h.pos).mono fun _ h => mul_pos (mul_pos two_pos h.1) h.2) ?_
  · filter_upwards [h.center] with a ha
    simp [square, ha]
  have he : Tendsto (fun p => sample F p / base x p) (slab g w) (𝓝 1) := by
    have hz : Tendsto (fun p => (base x p)⁻¹) (slab g w) (𝓝 0) := by
      have hh := continuous_ofReal.continuousAt.tendsto.comp
        ((tendsto_inv_atTop_zero.comp hx).comp (slab_fst (w := w)))
      simpa only [comp_def, base, ofReal_inv, ofReal_zero] using hh
    have hh := ((h.small_displacement hs).mul hz).add_const 1
    rw [zero_mul, zero_add] at hh
    refine hh.congr' ?_
    filter_upwards [slab_fst.eventually hx'] with p hp
    have hp' : base x p ≠ 0 := ofReal_ne_zero.mpr hp.ne'
    simp [sub_mul, hp', div_eq_mul_inv]
  have hh := he.mul h.normalized
  rw [one_mul] at hh
  refine hh.congr' ?_
  filter_upwards [h.diff] with p hp
  simp only [slope, base, sample, (hp.hasDerivAt.fun_pow 2).deriv, ofReal_mul, ofReal_ofNat]
  ring

theorem phase (u : β → ℝ) : Vertical g w (fun a => point (u a)) u (fun _ => (1 : ℝ)) := by
  refine of_normalized (Eventually.of_forall fun _ => point_zero _)
    (Eventually.of_forall fun _ => (point_deriv _ _).differentiableAt)
    (Eventually.of_forall fun _ => one_pos) ?_
  simpa [slope, base, (point_deriv _ _).deriv] using
    (tendsto_const_nhds : Tendsto (fun _ : β × ℝ => I) (slab g w) (𝓝 I))

theorem slow {u c : β → ℝ} (hw : Tendsto w g (𝓝 0)) (hc : ∀ᶠ a in g, 0 < c a) :
    Vertical g w (fun a v => c a * Complex.exp (point (u a) v))
      (c * (Real.exp ∘ u)) (c * (Real.exp ∘ u)) := by
  have h : Tendsto (w * (fun _ => (1 : ℝ))) g (𝓝 0) := hw.congr (fun _ => (mul_one _).symm)
  have hv := ((phase u).exp h).mul_real hc
  exact hv.congr .rfl .rfl (Eventually.of_forall fun _ => by simp)

def complexTower (m : ℕ) (x : ℂ) := Complex.exp^[m] (Complex.exp x ^ 2)

theorem tower (h : Vertical g w F x d) (hx : Tendsto x g atTop) (m : ℕ)
    (hw : Width g w (fun a => towerValue m (x a) * (towerRate m (x a) * d a))) :
    Vertical g w (fun a v => complexTower m (F a v)) (fun a => towerValue m (x a))
      (fun a => towerValue m (x a) * (towerRate m (x a) * d a)) := by
  induction m with
  | zero =>
    have hx' := Real.tendsto_exp_atTop.comp hx
    have he : ((Real.exp ∘ x) * d) =o[g]
        (fun a => towerValue 0 (x a) * (towerRate 0 (x a) * d a)) := by
      have hh := littleO_mul_grows ((Real.exp ∘ x) * d) (hx'.const_mul_atTop two_pos)
      refine hh.congr_right fun a => ?_
      simp [towerValue, towerRate]; ring
    have h' := h.exp (hw.small ((littleO_mul_grows d hx').trans he))
    have hs := h'.squared hx' (hw.small he)
    refine hs.congr .rfl .rfl (Eventually.of_forall fun a => ?_)
    simp [towerValue, towerRate]; ring
  | succ m ih =>
    let V := fun a => towerValue m (x a)
    let D := fun a => V a * (towerRate m (x a) * d a)
    have hv : Tendsto V g atTop := Layout.headTower_grows _ (Real.tendsto_exp_atTop.comp hx)
    have he : (Real.exp ∘ V) * D =
        (fun a => towerValue (m+1) (x a) * (towerRate (m+1) (x a) * d a)) := by
      ext a
      simp only [Pi.mul_apply, comp_apply, D, V, towerRate_succ, towerValue_succ]
      ring
    rw [← he] at hw
    have hd := hw.small (littleO_mul_grows D (Real.tendsto_exp_atTop.comp hv))
    have hh := (ih (width_of_small hd)).exp hd
    exact hh.congr (Eventually.of_forall fun _ => funext fun _ => (iterate_succ_apply' ..).symm)
      (Eventually.of_forall fun _ => (towerValue_succ ..).symm) (EventuallyEq.of_eq he)

theorem dominated (h : Vertical g w G y e) {c : ℝ} (hc : 0 < c) (he : Tendsto e g atTop)
    (hd : (d - c • e) =o[g] e) (h0 : ∀ᶠ a in g, F a 0 = x a)
    (hf : ∀ᶠ p in slab g w, DifferentiableAt ℝ (F p.1) p.2)
    (hs : (slope F - (c : ℂ) • slope G) =o[slab g w] base e) :
    Vertical g w F x d := by
  have hh := (hs.add (h.error.const_smul_left (c : ℂ))).sub
    ((base_littleO (w := w) hd).const_smul_left I)
  refine ⟨h0, hf, (grows_of_remainder he hc hd).eventually_gt_atTop 0, ?_⟩
  refine (hh.trans_isBigO (base_bigO (controls_of_remainder hc he hd).2)).congr_left ?_
  intro p
  simp only [Pi.sub_apply, Pi.smul_apply, base, smul_eq_mul, ofReal_mul, ofReal_sub]
  ring

theorem affine {ι : Type*} [Fintype ι] {k : ι} {c : ι → ℝ} {V : ι → VPath β}
    {X D : ι → β → ℝ} {B : VPath β}
    (hc : 0 < c k) (hk : Tendsto (D k) g atTop)
    (hd : (d - c k • D k) =o[g] D k) (h0 : ∀ᶠ a in g, F a 0 = x a)
    (hv : ∀ j, c j ≠ 0 → Vertical g w (V j) (X j) (D j))
    (hj : ∀ j, c j ≠ 0 → j ≠ k → D j =o[g] D k)
    (hb : ∀ᶠ p in slab g w, DifferentiableAt ℝ (B p.1) p.2)
    (hs : slope B =o[slab g w] base (D k))
    (he : F = fun a v => (∑ j, (c j : ℂ) * V j a v) + B a v) :
    Vertical g w F x d := by
  classical
  have hf : ∀ᶠ p in slab g w, HasDerivAt (F p.1)
      ((∑ j, (c j : ℂ) * slope (V j) p) + slope B p) p.2 := by
    have hd' : ∀ᶠ p in slab g w, ∀ j, HasDerivAt (fun t => (c j : ℂ) * V j p.1 t)
        ((c j : ℂ) * slope (V j) p) p.2 := by
      refine eventually_all.mpr fun j => ?_
      by_cases h : c j = 0
      · simp only [h, ofReal_zero, zero_mul]
        exact Eventually.of_forall fun _ => hasDerivAt_const _ _
      exact (hv j h).diff.mono fun _ hd => hd.hasDerivAt.const_mul _
    rw [he]
    filter_upwards [hd', hb] with p hd hb
    exact (HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hd j).add hb.hasDerivAt
  refine (hv k hc.ne').dominated hc hk hd h0 (hf.mono fun _ h => h.differentiableAt) ?_
  have hr : (∑ j ∈ Finset.univ.erase k, (c j : ℂ) • slope (V j)) =o[slab g w] base (D k) := by
    refine IsLittleO.sum fun j hm => ?_
    by_cases h : c j = 0
    · rw [h, ofReal_zero, zero_smul]
      exact isLittleO_zero _ _
    exact ((hv j h).slope_bigO.trans_isLittleO
      (base_littleO (hj j h (Finset.mem_erase.mp hm).1))).const_smul_left _
  refine (hr.add hs).congr' ?_ .rfl
  filter_upwards [hf] with p hp
  have he' : slope F p = _ := hp.deriv
  simp only [Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, he']
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
  abel

end Vertical
end Hilbert16.Flags

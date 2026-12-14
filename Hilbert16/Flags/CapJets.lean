module

public import Hilbert16.Flags.LogJets

@[expose] public section

/-!
# Jets at a harmonic transition

In reciprocal coordinates the slow and fast terms add. Either the
logarithm of the harmonic gap controls the lower logarithm, or the
small weight of the fast term absorbs any fixed power of it.
-/

open Filter Asymptotics Function
open scoped Topology

noncomputable section

namespace Hilbert16.Flags

variable {β : Type*} {g : Filter β} {t x y z d : β → ℝ} {F G : VPath β} {m : ℕ}

theorem cap_cost (hx : Tendsto x g atTop) (hz : Tendsto z g atTop)
    (hxy : x ≤ᶠ[g] y) (hy : ∀ᶠ a in g, 3/4*z a ≤ Real.log (y a)) (k : ℕ) :
    cost y⁻¹ (square z) k =O[g] cost x⁻¹ (loss x) k := by
  have hpow := ((isLittleO_pow_exp_pos_mul_atTop (2*k) (by norm_num : (0:ℝ)<3/8)).comp_tendsto
    hz).bound one_pos
  refine IsBigO.of_bound (9^k) ?_
  filter_upwards [hx.eventually_gt_atTop 0, (Real.tendsto_log_atTop.comp hx).eventually_ge_atTop 1,
    hz.eventually_ge_atTop 0, hxy, hy, hpow] with a hx hl hz hxy hy hp
  have hy' := hx.trans_le hxy
  change 1 ≤ Real.log (x a) at hl
  simp only [cost,square,loss,comp_apply,Pi.inv_apply]
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  rw [inv_mul_eq_div,inv_mul_eq_div,← mul_div_assoc,div_le_div_iff₀ hy' hx]
  by_cases hh : y a ≤ x a ^ 2
  · have hle := Real.log_le_log hy' hh
    rw [Real.log_pow] at hle
    norm_num only [Nat.cast_ofNat] at hle
    have hz' : z a ≤ 3*Real.log (x a) := by linarith
    have hb : z a ^ 2 ≤ 9 * Real.log (x a)^2 := by nlinarith
    rw [← mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) hb _) hxy hx.le (by positivity)
  have he : Real.exp (3/8*z a)^2 ≤ y a := by
    rw [pow_two,← Real.exp_add,show 3/8*z a+3/8*z a = 3/4*z a by ring]
    exact (Real.le_log_iff_exp_le hy').mp hy
  change ‖z a^(2*k)‖ ≤ 1*‖Real.exp (3/8*z a)‖ at hp
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),one_mul,pow_mul] at hp
  have hb : Real.exp (3/8*z a) * x a ≤ y a := by
    nlinarith only [he,not_le.mp hh,sq_nonneg (Real.exp (3/8*z a)-x a)]
  refine ((mul_le_mul_of_nonneg_right hp hx.le).trans hb).trans ?_
  apply le_mul_of_one_le_left hy'.le
  rw [← mul_pow]
  exact one_le_pow₀ (by nlinarith)

theorem inv_cost {x y : β → ℝ} (hx : Tendsto x g atTop) (hle : x ≤ᶠ[g] y) :
    y⁻¹ =O[g] x⁻¹ := by
  refine IsBigO.of_bound' ?_
  filter_upwards [hx.eventually_gt_atTop 0,hle] with a ha hb
  have hc := ha.trans_le hb
  simp only [Pi.inv_apply, norm_inv, Real.norm_of_nonneg ha.le,Real.norm_of_nonneg hc.le]
  exact inv_anti₀ ha hb

theorem size_times_inv (x : β → ℝ) (g : Filter β) :
    (x*x⁻¹) =O[g] (1 : β → ℝ) := by
  refine IsBigO.of_bound' (Eventually.of_forall fun a => ?_)
  by_cases hx : x a = 0 <;> simp [hx]

theorem Jet.reciprocal (h : Jet m g t F x d) (hx : Tendsto x g atTop)
    (he : ∀ᶠ a in g, x a / 2 ≤ ‖F a (t a)‖) : Jet m g t F⁻¹ x⁻¹ d := by
  have hh := (hx.eventually_gt_atTop 0).and he
  have hn := hh.mono fun _ h => norm_pos_iff.mp ((half_pos h.1).trans_le h.2)
  refine h.inv hn (IsBigO.of_bound 2 ?_) (by rw [mul_comm]; exact size_times_inv x g)
  filter_upwards [hh] with a ha
  simp only [Pi.inv_apply,norm_inv,Real.norm_of_nonneg ha.1.le]
  exact (inv_anti₀ (half_pos ha.1) ha.2).trans_eq (by ring)

private theorem inv_sum {X Y : ℂ} (hx : X ≠ 0) (hy : Y ≠ 0) :
    X⁻¹ + Y⁻¹ = (X+Y)/(X*Y) := by field_simp; ring

theorem LogJet.cap {h : β → ℝ} (hf : Jet m g t F x 1) (hg : Jet m g t G y (square z))
    (hh : Tendsto h g atTop) (hz : Tendsto z g atTop) (hx : h ≤ᶠ[g] x) (hy : h ≤ᶠ[g] y)
    (hfloor : ∀ᶠ a in g, 3/4*z a ≤ Real.log (y a))
    (hF : ∀ᶠ a in g, x a/2 ≤ ‖F a (t a)‖) (hG : ∀ᶠ a in g, y a/2 ≤ ‖G a (t a)‖)
    (hden : ∀ᶠ a in g, F a (t a) + G a (t a) ≠ 0)
    (hsize : (fun a => Vertical.parallel F G a (t a)) =O[g] h) :
    LogJet m g t (Vertical.parallel F G) h := by
  have hx' := tendsto_atTop_mono' _ hx hh
  have hy' := tendsto_atTop_mono' _ hy hh
  have hi := (hf.reciprocal hx' hF).mono (inv_cost hh hx)
    ((isLittleO_const_id_atTop (1:ℝ)).comp_tendsto (loss_grows hh)).isBigO
  have hj := hg.reciprocal hy' hG
  have hj' : Jet m g t G⁻¹ h⁻¹ (loss h) :=
    ⟨hj.smooth,fun k hk => (hj.bound k hk).trans (cap_cost hh hz hy hfloor k)⟩
  have hpos : ∀ᶠ a in g, F a (t a) ≠ 0 ∧ G a (t a) ≠ 0 := by
    filter_upwards [hx'.eventually_gt_atTop 0,hy'.eventually_gt_atTop 0,hF,hG] with a hx hy hF hG
    exact ⟨norm_pos_iff.mp ((half_pos hx).trans_le hF),norm_pos_iff.mp ((half_pos hy).trans_le hG)⟩
  let Q := F⁻¹ + G⁻¹
  have hn : ∀ᶠ a in g, Q a (t a) ≠ 0 := by
    filter_upwards [hpos,hden] with a ha hb
    simp only [Q,Pi.add_apply,Pi.inv_apply,inv_sum ha.1 ha.2]
    exact div_ne_zero hb (mul_ne_zero ha.1 ha.2)
  have he : ∀ᶠ a in g, Vertical.parallel F G a =ᶠ[𝓝 (t a)] Q⁻¹ a := by
    filter_upwards [hpos,hf.smooth,hg.smooth] with a ha hf hg
    filter_upwards [hf.continuousAt.eventually_ne ha.1,hg.continuousAt.eventually_ne ha.2]
      with v hf hg
    simp only [Vertical.parallel,Q,Pi.add_apply,Pi.inv_apply,inv_sum hf hg,inv_div]
  have hs : (fun a => (Q a (t a))⁻¹) =O[g] h :=
    hsize.congr' (he.mono fun _ ha => ha.eq_of_nhds) .rfl
  exact ((hi.add hj').inv hn hs (size_times_inv h g)).congr he

end Hilbert16.Flags

module

public import Hilbert16.Flags.Jet
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-! # Polylogarithmic losses for jets -/

open Filter Asymptotics Function
open scoped Topology

noncomputable section

namespace Hilbert16.Flags

variable {β : Type*} {g : Filter β} {t x y d : β → ℝ} {F G : VPath β} {m k : ℕ}

def loss (x : β → ℝ) : β → ℝ := square (Real.log ∘ x)

theorem loss_grows (hx : Tendsto x g atTop) : Tendsto (loss x) g atTop :=
  grows_square (Real.tendsto_log_atTop.comp hx)

theorem loss_mono (hx : Tendsto x g atTop) (hy : Tendsto y g atTop) (hh : x =O[g] y) :
    loss x =O[g] loss y := by
  refine square_bigO ?_
  obtain ⟨c,hc⟩ := hh.bound
  refine IsBigO.of_bound 2 ?_
  filter_upwards [hc, hx.eventually_ge_atTop 1, hy.eventually_ge_atTop (max c 1)]
    with a hh hx hy
  obtain ⟨hc,hy⟩ := max_le_iff.mp hy
  have hx' := zero_lt_one.trans_le hx
  have hy' := zero_lt_one.trans_le hy
  rw [Real.norm_of_nonneg hx'.le,Real.norm_of_nonneg hy'.le] at hh
  have hp := Real.log_le_log hx' (hh.trans (mul_le_mul_of_nonneg_right hc hy'.le))
  rw [Real.log_mul hy'.ne' hy'.ne'] at hp
  simp only [comp_apply,Real.norm_of_nonneg (Real.log_nonneg hx),
    Real.norm_of_nonneg (Real.log_nonneg hy)]
  linarith

theorem loss_small (hx : Tendsto x g atTop) {ε : ℝ} (he : 0 < ε) (k : ℕ) :
    (fun a => loss x a ^ k) =o[g] (fun a => x a ^ ε) := by
  have hh := (isLittleO_log_rpow_rpow_atTop (↑(2*k):ℝ) he).comp_tendsto hx
  exact hh.congr_left fun a => by simp only [comp_apply, loss, square, Real.rpow_natCast, pow_mul]

theorem cost_small (hx : Tendsto x g atTop) {ε : ℝ} (he : 0 < ε) (k : ℕ) :
    cost x (loss x) k =o[g] (fun a => x a ^ (1+ε)) := by
  refine ((isBigO_refl x g).mul_isLittleO (loss_small hx he k)).congr' .rfl ?_
  filter_upwards [hx.eventually_gt_atTop 0] with a ha
  rw [Real.rpow_add ha,Real.rpow_one]

abbrev LogJet (m : ℕ) (g : Filter β) (t : β → ℝ) (F : VPath β) (x : β → ℝ) :=
  Jet m g t F x (loss x)

namespace LogJet

theorem weigh (h : LogJet m g t F x) (hx : Tendsto x g atTop) (hy : Tendsto y g atTop)
    (hxy : x =O[g] y) : LogJet m g t F y :=
  h.mono hxy (loss_mono hx hy hxy)

theorem join (h : LogJet m g t F x) (h' : LogJet m g t G y)
    (hx : Tendsto x g atTop) (hy : Tendsto y g atTop) :
    LogJet m g t (F+G) (x+y) := by
  have hz := hx.atTop_add_atTop hy
  have hl := bigO_of_eventuallyLE hx ((hy.eventually_ge_atTop 0).mono
    fun a h => le_add_of_nonneg_right (a := x a) h)
  have hr := bigO_of_eventuallyLE hy ((hx.eventually_ge_atTop 0).mono
    fun a h => le_add_of_nonneg_left (a := y a) h)
  exact (h.weigh hx hz hl).add (h'.weigh hy hz hr)

theorem of_bounded (h : Jet m g t F 1 1) (hy : Tendsto y g atTop) : LogJet m g t F y :=
  h.mono ((isLittleO_const_id_atTop (1:ℝ)).comp_tendsto hy).isBigO
    ((isLittleO_const_id_atTop (1:ℝ)).comp_tendsto (loss_grows hy)).isBigO

theorem small (h : LogJet m g t F x) (hx : Tendsto x g atTop) {ε : ℝ} (he : 0 < ε) (hk : k ≤ m) :
    jet t F k =o[g] (fun a => x a ^ (1+ε)) :=
  (h.bound k hk).trans_isLittleO (cost_small hx he k)

theorem rough (h : LogJet m g t F x) (hx : Tendsto x g atTop) (hk : k ≤ m) :
    jet t F k =O[g] square x := by
  refine (h.small hx one_pos hk).isBigO.congr_right fun a => ?_
  norm_num [square]

theorem exp_size (h : LogJet m g t F x) (hx : Tendsto x g atTop)
    (he : (fun a => Complex.exp (F a (t a))) =O[g] y) :
    Jet m g t (fun a v => Complex.exp (F a v)) y (square x) := by
  refine Jet.exp_of h.smooth (fun k hk hkm => (h.rough hx hkm).trans ?_) he
  refine bigO_of_eventuallyLE (grows_square hx) ?_
  filter_upwards [(grows_square hx).eventually_ge_atTop 1] with a ha
  simpa only [pow_one] using pow_le_pow_right₀ ha hk

theorem exp (h : LogJet m g t F x) (hx : Tendsto x g atTop)
    (he : (fun a => Complex.exp (F a (t a))) =O[g] (Real.exp ∘ x)) :
    LogJet m g t (fun a v => Complex.exp (F a v)) (Real.exp ∘ x) := by
  have heq : loss (Real.exp ∘ x) = square x := by ext; simp [loss,square]
  unfold LogJet
  rw [heq]
  exact h.exp_size hx he

theorem square_bound (h : LogJet m g t F x) (hx : Tendsto x g atTop) :
    LogJet m g t (fun a v => F a v ^ 2) (square x) :=
  h.squared.mono (isBigO_refl _ _) (loss_mono hx (grows_square hx) (littleO_square hx).isBigO)

theorem affine {ι : Type*} [Fintype ι] {c : ι → ℂ} {V : ι → VPath β} {X : ι → β → ℝ}
    (hx : Tendsto x g atTop) (hj : ∀ j, c j ≠ 0 → LogJet m g t (V j) (X j))
    (hg : ∀ j, c j ≠ 0 → Tendsto (X j) g atTop) (hb : ∀ j, c j ≠ 0 → X j =O[g] x)
    (hf : Jet m g t F 1 1) :
    LogJet m g t (fun a v => (∑ j, c j * V j a v) + F a v) x := by
  have hh : LogJet m g t (∑ j, fun a v => c j * V j a v) x := by
    refine Jet.sum fun j _ => ?_
    by_cases h : c j = 0
    · simp only [h,zero_mul]
      exact Jet.zero ..
    exact ((hj j h).weigh (hg _ h) hx (hb _ h)).scaled _
  refine (hh.add (of_bounded hf hx)).congr (Eventually.of_forall fun _ => Eventually.of_forall fun _ => ?_)
  simp only [Pi.add_apply,Finset.sum_apply]

end LogJet
end Hilbert16.Flags

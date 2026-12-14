module

public import Hilbert16.Flags.MasterDensity

@[expose] public section

/-! Interpolation based on the cosine divided by the height
avoids differentiating the speed at the junction. -/

noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.Layout
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
    (a : α) (b : Fin (n+1) → ℂ → ℂ) (i : Fin (n+1)) (ε : ℝ) (z : ℂ)

def taperValue := Real.smoothTransition (L.cosine a b i z/(ε*|z.im|)-1)

def taper := if |z.im| * L.rate a b i z.re ≤ 2 then
  if z.im = 0 then 1 else L.taperValue a b i ε z else (0:ℝ)

lemma taper_range : L.taper a b i ε z ∈ Icc 0 1 := by
  unfold taper
  split
  · split
    · exact ⟨zero_le_one,le_rfl⟩
    exact ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  exact ⟨le_rfl,zero_le_one⟩

variable {L a b i ε z} {B : ℝ}
local notation "θ" => L.path a b i
local notation "Λ" => L.rate a b i
local notation "γ" => L.cosine a b i
local notation "χ" => L.taper a b i ε

structure TaperAt (L : Layout f l n) (a : α) (b : Fin (n+1) → ℂ → ℂ)
    (i : Fin (n+1)) (ε B : ℝ) (z : ℂ) : Prop where
  outside : z ∉ L.targetCore a b B i (ε/4) → L.taper a b i ε =ᶠ[𝓝 z] 0
  inside : z ∈ L.targetCore a b B i (5*ε) → L.taper a b i ε =ᶠ[𝓝 z] 1
  belt : ¬ L.taper a b i ε =ᶠ[𝓝 z] 0 → ¬ L.taper a b i ε =ᶠ[𝓝 z] 1 →
    1/4 ≤ |z.im| * L.rate a b i z.re ∧ L.taper a b i ε =ᶠ[𝓝 z] L.taperValue a b i ε

theorem taper_at (hu : -B ≤ z.re) (he : ε ∈ Ioc (0:ℝ) 1) (hΛ : 4 ≤ Λ z.re)
    (hr : ContinuousAt Λ z.re)
    (hz : |z.im| * Λ z.re ≤ 2 → ContinuousAt θ z ∧ |(θ z).im-z.im*Λ z.re| ≤ 1/4) :
    L.TaperAt a b i ε B z := by
  have hp : 0 < Λ z.re := by linarith
  have hc : ContinuousAt (fun t : ℂ => |t.im| * Λ t.re) z := continuous_im.continuousAt.abs.mul (hr.comp continuous_re.continuousAt)
  rcases le_or_gt (|z.im| * Λ z.re) 2 with hw|hw
  swap
  · have h₀ : χ =ᶠ[𝓝 z] 0 := by
      filter_upwards [hc.tendsto.eventually_const_lt hw] with w hh
      rw [taper,ite_eq_right hh.not_ge];rfl
    exact ⟨fun _ => h₀,fun hx => (hw.not_ge hx.1.2.1).elim,fun h => (h h₀).elim⟩
  obtain ⟨ha,hb⟩ := hz hw
  have ht := abs_abs_sub_abs_le_abs_sub (θ z).im (z.im*Λ z.re)
  rw [abs_mul,abs_of_pos hp] at ht
  obtain ⟨hl,hh⟩ := abs_le.mp (ht.trans hb)
  have hu' : |(θ z).im| < Real.pi+Real.pi/2 := by linarith [Real.pi_gt_three]
  have hcos : ContinuousAt γ z := Real.continuous_cos.continuousAt.comp (continuous_im.continuousAt.comp ha)
  have hval : ContinuousAt (fun t : ℂ => ε*|t.im|) z := continuousAt_const.mul continuous_im.continuousAt.abs
  have hsmall (hs : |z.im| * Λ z.re ≤ 1/4) : 1/2 ≤ γ z := by
    unfold cosine
    rw [← Real.cos_abs,← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_three])
  have hleft (hs : γ z < ε*|z.im|) : χ =ᶠ[𝓝 z] 0 := by
    have him : z.im ≠ 0 := by
      intro h
      have hu := hsmall (by rw [h,abs_zero,zero_mul];norm_num)
      rw [h,abs_zero,mul_zero] at hs
      linarith
    filter_upwards [continuous_im.continuousAt.eventually_ne him,hcos.eventually_lt hval hs] with t ht hs
    unfold taper
    split
    · exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((div_le_one (mul_pos he.1 (abs_pos.mpr ht))).mpr hs.le))
    rfl
  have hpos (hs : 0 < γ z) : |(θ z).im| < Real.pi/2 := by
    by_contra! ht
    have hh := Real.cos_nonpos_of_pi_div_two_le_of_le ht hu'.le
    rw [Real.cos_abs] at hh
    exact hs.not_ge hh
  have hwide (hs : 0 < γ z) : |z.im| * Λ z.re < 2 := by linarith [hpos hs,Real.pi_lt_d4]
  have hright (hs : 2*(ε*|z.im|) < γ z) : χ =ᶠ[𝓝 z] 1 := by
    have ht := hwide ((show 0 ≤ 2*(ε*|z.im|) from mul_nonneg (by norm_num) (mul_nonneg he.1.le (abs_nonneg _))).trans_lt hs)
    filter_upwards [hc.tendsto.eventually_lt_const ht,(continuousAt_const.mul hval).eventually_lt hcos hs] with w hw hs
    rw [taper,ite_eq_left hw.le]
    split
    · rfl
    rename_i h
    refine Real.smoothTransition.one_of_one_le ?_
    have hh := (le_div_iff₀ (mul_pos he.1 (abs_pos.mpr h))).mpr hs.le
    linarith
  have hcore (hs : ε*|z.im| ≤ γ z) : z ∈ L.targetCore a b B i (ε/4) := by
    have hm : ε/4 ≤ Λ z.re * γ z := by
      rcases le_or_gt (|z.im| * Λ z.re) (1/4) with hu|hu
      · nlinarith only [he.2,hΛ,mul_le_mul_of_nonneg_left (hsmall hu) hp.le]
      linarith only [mul_le_mul_of_nonneg_left hu.le he.1.le,mul_le_mul_of_nonneg_left hs hp.le]
    have hc := pos_of_mul_pos_right ((div_pos he.1 (by norm_num)).trans_le hm) hp.le
    exact ⟨⟨hu,hw,(hpos hc).le⟩,hm⟩
  refine ⟨fun h => hleft (lt_of_not_ge fun t => h (hcore t)),fun h => hright ?_,fun h₀ h₁ => ?_⟩
  · apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [mul_le_mul_of_nonneg_left hw he.1.le,he.1,h.2]
  have hs := hcore (le_of_not_gt fun t => h₀ (hleft t))
  have ht : 1/4 ≤ |z.im| * Λ z.re := by
    apply le_of_not_gt
    intro hu
    refine h₁ (hright ?_)
    apply lt_of_mul_lt_mul_left _ hp.le
    nlinarith only [mul_le_mul_of_nonneg_left hu.le he.1.le,he.2,hΛ,mul_le_mul_of_nonneg_left (hsmall hu.le) hp.le]
  have him : z.im ≠ 0 := by intro h;rw [h,abs_zero,zero_mul] at ht;norm_num at ht
  refine ⟨ht,?_⟩
  have hw := hwide (pos_of_mul_pos_right ((div_pos he.1 (by norm_num)).trans_le hs.2) hp.le)
  filter_upwards [continuous_im.continuousAt.eventually_ne him,hc.tendsto.eventually_lt_const hw] with w ht hw
  rw [taper,ite_eq_left hw.le,ite_eq_right ht]

end Hilbert16.Flags.Layout




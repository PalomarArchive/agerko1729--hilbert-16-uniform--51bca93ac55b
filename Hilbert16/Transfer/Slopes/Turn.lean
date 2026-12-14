module

public import Hilbert16.Transfer.Comparable.Motion

@[expose] public section

/-! The gap speed forces a large ratio between the directional
cosines on the collar, even when the two angular speeds are close. -/

noncomputable section

namespace Hilbert16.Flags.Layout.Moving

open Set Filter Topology Gluing

variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}

def cosine (i : Fin (n+1)) (x : β × ℂ) := Real.cos (T.logScale i x).im
def speed (i : Fin (n+1)) (x : β × ℂ) := L.rate (T.a x.1) (T.b x.1) i x.2.re

lemma radial (i x) : T.re i x = T.modulus i x * T.cosine i x := Complex.exp_re _

lemma speed_gap (hj : j < i) (k O) : Tendsto (T.speed i-T.speed j) (T.points k O) atTop := by
  refine tendsto_atTop_mono' _ ?_ ((T.gap_large hj k O).atTop_div_const two_pos)
  filter_upwards [T.here k O] with x hx
  have hv := (T.back _ _).le.trans hx.2
  have ht := ((T.D x.1).gapRate hj).lower _ hv
  rw [(T.D x.1).rate_eq hj hv] at ht
  exact ht

lemma cosine_order (hj : j < i) (k) :
    ∀ᶠ x in T.points k (T.sector i), 0 ≤ T.cosine i x ∧ T.cosine i x ≤ T.cosine j x := by
  filter_upwards [T.here _ _] with x hx
  have hp := ((T.D x.1).strip i _ hx.1).phases _ hj
  have he := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (hx.1.2.2.trans (half_le_self Real.pi_pos.le)) hp.le
  rw [Real.cos_abs,Real.cos_abs] at he
  exact ⟨Real.cos_nonneg_of_mem_Icc (abs_le.mp hx.1.2.2),he⟩

lemma collar_turn (hj : j < i) (k) (he : ε ∈ Ioc (0:ℝ) 1) (H : ℝ) :
    ∀ᶠ x in T.points k (T.collar i ε), H*T.cosine i x ≤ T.cosine j x := by
  filter_upwards [T.here _ _,(T.speed_gap hj k _).eventually_ge_atTop (32*|H|)] with x hx hg
  have hu := (T.back _ _).le.trans hx.2
  let D := T.D x.1
  have hp := (D.strip i x.2 ⟨hu,hx.1.1,hx.1.2.1⟩).phases j hj
  have h₁ : T.speed i x*T.cosine i x + (T.speed i x - T.speed j x) ≤ 16*T.speed i x*T.cosine j x := hp.lower
  have h₂ : T.speed i x*T.cosine i x ≤ 3/2*ε := hx.1.2.2.2
  have h₃ : 2/3*ε ≤ T.speed i x*T.cosine i x := hx.1.2.2.1
  have hv : 0 < T.speed i x := D.rate_pos i hu
  have hi : 0 ≤ T.speed i x*T.cosine i x := by linarith [he.1]
  have hh : T.speed i x*T.cosine i x ≤ 2 := by linarith [he.2]
  apply le_of_mul_le_mul_left _ hv
  change 32*|H| ≤ T.speed i x-T.speed j x at hg
  linarith only [h₁,hg,hi,mul_le_mul (le_abs_self H) hh hi (abs_nonneg H)]

lemma direction (i k) : ∀ᶠ x in T.points k (T.sector i), 0 ≤ signed x.2.im (T.logScale i x).im := by
  filter_upwards [T.here _ _] with x hx
  let D := T.D x.1
  let u := x.2.re
  let v := x.2.im
  have hu : -B ≤ u := hx.1.1
  have hv : |v| ≤ 2/L.rate (T.a x.1) (T.b x.1) i u :=
    (le_div_iff₀ (D.rate_pos _ hu)).mpr hx.1.2.1
  have hh := ((D.geo i).at_height hu).turn.angle_nonneg ⟨abs_nonneg _,hv⟩
  have he : Flags.point u v=x.2 := point_re_im _
  unfold signed
  split
  next h =>
    rw [abs_of_nonneg (show 0 ≤ v from h),phase,he] at hh
    exact hh
  next h =>
    rw [abs_of_nonpos (show v ≤ 0 from le_of_not_ge h),phase,point_neg,
      L.path_conj _ ((D.geo i).symmetric _ (by linarith) _ hv),Complex.conj_im,he] at hh
    exact hh

lemma tilt_pos (hj : j < i) (k) :
    ∀ᶠ x in T.points k (T.sector i), 0 ≤ (T.Z j x / T.Z i x).re := by
  filter_upwards [T.direction i k,(T.direction j k).filter_mono (T.nested_log hj.le k),T.here _ _] with x hi hj' hx
  have h₁ : |(T.logScale i x).im| ≤ Real.pi/2 := hx.1.2.2
  have h₂ : |(T.logScale j x).im| ≤ Real.pi/2 := ((T.D x.1).sector_mono hj.le hx.1).2.2
  rw [abs_le] at h₁ h₂
  change 0 ≤ (Complex.exp _ / Complex.exp _).re
  rw [← Complex.exp_sub,Complex.exp_re,Complex.sub_im]
  refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ?_)
  change (T.logScale j x).im-(T.logScale i x).im ∈ Icc _ _
  unfold signed at hi hj'
  split_ifs at hi hj' <;> constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]

end Hilbert16.Flags.Layout.Moving


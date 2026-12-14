module

public import Hilbert16.Transfer.Charges
public import Hilbert16.Transfer.One.Extraction

@[expose] public section

/-! The inverse action remains regular on all intermediate
bands down to the leading logarithmic child. -/

noncomputable section

namespace Hilbert16.Flags.Layout.Moving

open Set Filter Topology Gluing

variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}


variable {r : Fin (n+1)} {M C ρ : ℝ} {c : Fin (n+1) → ℝ}

structure Intermediate (c : Fin (n+1) → ℝ) (r i : Fin (n+1)) (M : ℝ) : Prop where
  pos : 0 < A
  gap : L.GapBuffer A
  holo : ∀ᶠ x in m, L.Holo B M (T.b x)
  dep : L.dep r
  support : ∀ j < r, c j ≠ 0 → L.dep j
  lower : L.child r ≤ i
  upper : i < r

variable {T} [l.NeBot] [m.NeBot]
namespace Intermediate
variable (H : T.Intermediate c r i M)
include H

lemma small_layer (hd : 0 < δ) (k) :
    ∀ᶠ x in T.points k (T.zone i), ‖T.layer c (Finset.Iio r) x‖ ≤ δ*T.modulus r x := by
  let S := Finset.Iio r
  let D := ∑ j ∈ S, |c j|
  have ht : 0 ≤ D := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hu : ∀ᶠ x in T.points k (T.zone i), ∀ j ∈ S,
      ‖(c j:ℂ)*T.Z j x‖ ≤ |c j| * (δ/(D+1)*T.modulus r x) := by
    refine (eventually_all_finset _).mpr fun j hj => ?_
    by_cases h : c j = 0
    · simp [h]
    have hr := Finset.mem_Iio.mp hj
    filter_upwards [T.relative_modulus H.pos H.gap H.holo H.dep (H.support _ hr h) hr H.lower
      (show 0 < δ/(D+1) by positivity) k] with x hx
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,← T.modulus_eq]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  filter_upwards [hu] with x hx
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum hx)).trans ?_
  rw [← Finset.sum_mul]
  change D*(δ/(D+1)*_) ≤ _
  rw [← mul_assoc,← mul_div_assoc]
  refine mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr ?_) (Real.exp_pos _).le
  linarith

omit [l.NeBot] in
lemma large (k) : Tendsto (T.modulus r) (T.points k (T.zone i)) atTop :=
  T.modulus_large H.dep H.lower H.upper k

lemma remainder (hd : 0 < δ) (hb : ∀ᶠ x in T.points k (T.zone i), ‖G x‖ ≤ C) :
    ∀ᶠ x in T.points k (T.zone i), ‖T.layer c (Finset.Iio r) x + G x‖ ≤ δ*T.modulus r x := by
  filter_upwards [hb,H.small_layer (half_pos hd) k,
    ((H.large k).const_mul_atTop (half_pos hd)).eventually_ge_atTop C] with x h ht hC
  exact (norm_add_le _ _).trans (by linarith)

lemma shape (hρ : 0 < ρ) (hb : ∀ᶠ x in T.points k (T.zone i), ‖G x‖ ≤ C) :
    ∀ᶠ x in T.points k (T.zone i), ρ/2*T.modulus r x ≤ ‖T.action c r ρ G x‖ ∧
      ‖T.action c r ρ G x‖ ≤ 2*ρ*T.modulus r x := by
  filter_upwards [H.remainder (half_pos hρ) hb] with x he
  let y := (ρ:ℂ)*T.Z r x
  let z := T.layer c (Finset.Iio r) x + G x
  have hy : ‖y‖ = ρ*T.modulus r x := by simp [y,T.modulus_eq,abs_of_pos hρ]
  have h₁ := norm_add_le y z
  have h₂ := norm_sub_le (y+z) z
  rw [add_sub_cancel_right,hy] at h₂
  rw [hy] at h₁
  change ‖z‖ ≤ _ at he
  change _ ≤ ‖y+z‖ ∧ ‖y+z‖ ≤ _
  constructor <;> linarith [norm_nonneg z]

omit [m.NeBot] in
lemma analytic (hh : ∀ᶠ x in T.points k (T.zone i), AnalyticAt ℂ (sectionAt x.1 G) x.2) (ρ) :
    ∀ᶠ x in T.points k (T.zone i), AnalyticAt ℂ (sectionAt x.1 (T.action c r ρ G)) x.2 := by
  have h : ∀ᶠ x in T.points k (T.zone i), ∀ j ∈ Finset.Iio r,
      AnalyticAt ℂ (fun z => (c j:ℂ)*T.Z j (x.1,z)) x.2 := by
    refine (eventually_all_finset _).mpr fun j hj => ?_
    by_cases he : c j = 0
    · simp only [he,Complex.ofReal_zero,zero_mul]; exact Eventually.of_forall fun _ => analyticAt_const
    have hr := Finset.mem_Iio.mp hj
    have hd := H.support j hr he
    have hu := (L.head_difference H.dep hd hr).1.trans H.lower
    filter_upwards [T.dependent_log (k := k) hd hu H.holo] with x hx
    exact analyticAt_const.mul hx.1.cexp
  filter_upwards [hh,h,T.dependent_log (k := k) H.dep H.lower H.holo] with x hg h hr
  exact (analyticAt_const.mul hr.1.cexp).add ((Finset.analyticAt_fun_sum _ h).add hg)

lemma growth (hρ : 0 < ρ) (hb : ∀ᶠ x in T.points k (T.zone i), ‖G x‖ ≤ C) :
    T.Growth i k (T.zone i) (T.action c r ρ G) := by
  obtain ⟨D,hD,J,hJ,h⟩ := T.dependent_growth H.pos H.dep H.lower H.holo k
  refine ⟨D,hD,J+2*ρ,by positivity,?_⟩
  filter_upwards [H.shape hρ hb,h] with x hs h
  rw [← T.modulus_eq] at h
  rw [← add_assoc,Real.exp_add,mul_comm]
  exact hs.2.trans (mul_le_mul (by linarith [Real.add_one_le_exp (2*ρ)]) h
    (Real.exp_pos _).le (Real.exp_pos _).le)

end Intermediate
end Hilbert16.Flags.Layout.Moving


module

public import Hilbert16.Transfer.One.Rates
public import Hilbert16.Transfer.Affine

@[expose] public section

/-! Affine layer parameters enter the admissible complex region on the
whole buffered band. On a collar their rate has no fixed buffer loss. -/

noncomputable section

namespace Hilbert16.Flags.Layout.Moving

open Set Filter Topology Gluing

variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}


open Transfer.One
variable (c : Fin (n+1) → ℝ) {ρ C : ℝ}

lemma action_shape (hρ : 0 < ρ) (hs : T.points k O ≤ T.points k (T.sector i))
    (hb : ∀ᶠ x in T.points k O, ‖G x‖ ≤ C) :
    ∀ᶠ x in T.points k O, ρ/2*T.modulus i x ≤ ‖T.action c i ρ G x‖ ∧
      ‖T.action c i ρ G x‖ ≤ 2*ρ*T.modulus i x := by
  have ha : 0 < ρ/4 := by positivity
  filter_upwards [hb,(T.layer_order c i k ha).filter_mono hs,
    (((T.modulus_sector i k).const_mul_atTop ha).eventually_ge_atTop C).filter_mono hs] with x h ht hC
  have he := (norm_add_le (T.layer c (Finset.Iio i) x) (G x)).trans (add_le_add ht (h.trans hC))
  let y := (ρ:ℂ)*T.Z i x
  let z := T.layer c (Finset.Iio i) x + G x
  have hy : ‖y‖ = ρ*T.modulus i x := by simp [y,T.modulus_eq,abs_of_pos hρ]
  have h₁ := norm_add_le y z
  have h₂ := norm_sub_le (y+z) z
  rw [add_sub_cancel_right,hy] at h₂
  rw [hy] at h₁
  change ‖z‖ ≤ _ at he
  change _ ≤ ‖y+z‖ ∧ ‖y+z‖ ≤ _
  constructor <;> linarith [norm_nonneg z]

lemma major_growth (hs : T.points k O ≤ T.points k (T.zone i))
    (hb : ∀ᶠ x in T.points k O, ‖G x‖ ≤ C*T.modulus i x) :
    Expansion.Subexponential (T.points k O) (T.re i) G := by
  intro a ha
  refine ⟨C,?_⟩
  filter_upwards [hb,(T.log_small i k ha).filter_mono hs] with x h ht
  rw [neg_mul,sub_neg_eq_add,Real.exp_add]
  exact h.trans (mul_le_mul (by linarith [Real.add_one_le_exp C]) (Real.exp_le_exp.mpr ht)
    (Real.exp_pos _).le (Real.exp_pos _).le)

lemma action_lower {d : ℝ} (hA : 0 < A) (hd : d + (∑ j ∈ Finset.Iio i, |c j|) / A < ρ)
    (hb : ∀ᶠ x in T.points k (T.zone i), ‖G x‖ ≤ C) :
    ∀ᶠ x in T.points k (T.zone i), d * T.re i x ≤ (T.action c i ρ G x).re := by
  let a := (∑ j ∈ Finset.Iio i, |c j|)/A
  have ht : 0 < ρ-(d+a) := sub_pos.mpr hd
  filter_upwards [hb,T.layer_buffer c hA i k,((T.re_large i k).const_mul_atTop ht).eventually_ge_atTop C]
    with x h hl hx
  rw [T.action_re]
  change _ ≤ a*T.re i x at hl
  linarith only [(abs_le.mp hl).1,(abs_le.mp ((Complex.abs_re_le_norm _).trans h)).1,hx]

lemma action_domain (hA : 0 < A) (hd : (∑ j ∈ Finset.Iio i, |c j|) / A < ρ)
    (hb : ∀ᶠ x in T.points k (T.zone i), ‖G x‖ ≤ C) :
    Transfer.One.Domain (T.points k (T.zone i)) (T.action c i ρ G) := by
  let a := (∑ j ∈ Finset.Iio i, |c j|)/A
  have ha : 0 ≤ a := div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hA.le
  have hp := ha.trans_lt hd
  have hq := T.action_shape c hp (T.sectors k i) hb
  refine Domain.build (T.re_large i k) (T.major_growth le_rfl (hq.mono fun _ h => h.2))
    (half_pos (sub_pos.mpr hd)) (T.action_lower c hA (by linarith) hb)

variable [m.NeBot]

lemma collar_zone (i k) (he : ε ∈ Ioc (0:ℝ) 1) :
    T.points k (T.collar i ε) ≤ T.points k (T.zone i) :=
  (T.collar_core i k he).trans (T.core_zone _ _ ⟨half_pos he.1,by linarith [he.2]⟩)

theorem action_collar (hρ : 0 < ρ) (he : ε ∈ Ioc (0:ℝ) 1)
    (hb : ∀ᶠ x in T.points k (T.collar i ε), ‖G x‖ ≤ C) :
    Transfer.One.Rates (T.points k (T.collar i ε)) (T.re i) (T.modulus i) (T.action c i ρ G) ρ := by
  have hh : ε/2 ∈ Ioc (0:ℝ) 1 := ⟨half_pos he.1,by linarith [he.2]⟩
  have ht := T.collar_zone i k he
  have hv := (T.re_large i k).mono_left ht
  have hq := T.action_shape c hρ (ht.trans (T.sectors k i)) hb
  refine ⟨hρ,hv,hq,?_,T.major_growth ht (hq.mono fun _ h => h.2),fun _ hd => T.collar_narrow i k he hd⟩
  intro d hd
  have hp := half_pos (sub_pos.mpr hd)
  filter_upwards [hb,(T.layer_core c i k hh hp).filter_mono (T.collar_core i k he),
    (hv.const_mul_atTop hp).eventually_ge_atTop C] with x h hl hx
  rw [T.action_re]
  linarith only [(abs_le.mp hl).1,(abs_le.mp ((Complex.abs_re_le_norm _).trans h)).1,hx]

end Hilbert16.Flags.Layout.Moving

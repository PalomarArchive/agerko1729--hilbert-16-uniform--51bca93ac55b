module

public import Hilbert16.Flags.Segment.TrackPhase

@[expose] public section

/-! Regularity of the actual complex weights, simultaneously
for all fixed exponents on each sufficiently late ray. -/

noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Moving
open TargetFamily Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β}
  {f : Frame α} {n d k : ℕ} {M B A p U C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β × ℂ → Gaussian.Request ι d} {i : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {drift : Option ℝ} {T : L.Moving m A B U p drift}
  {P X : L.TargetFamily (T.points 0 (T.zone i)) B (Y:=ι→ℂ)}
local notation "ℛ" => T.points 0 (T.zone i)

variable {g : β × ℂ → Point n (ι→ℂ)}

open Expansion
variable {O : β → Set ℂ} {F G : β × ℂ → ℂ}

lemma Regular.const (a : ℂ) : T.Regular i k O (fun _ => a) :=
  .of_hol (.of_forall fun _ => analyticAt_const) (.bounded (.of_forall fun _ => le_rfl))

lemma Regular.germs (h : T.Regular i k O F)
    (he : ∀ᶠ x in T.points k O,sectionAt x.1 G =ᶠ[𝓝 x.2] sectionAt x.1 F) :
    T.Regular i k O G := by
  obtain ⟨C,hC,K,hK,hh⟩ := h.growth
  refine ⟨(h.smooth.and he).mono fun _ h => h.1.congr_of_eventuallyEq h.2,⟨C,hC,K,hK,?_⟩,
    h.costs.congr (he.mono fun _ h => (Gluing.dbar_congr h).symm)⟩
  filter_upwards [hh,he] with x hh he
  exact (congrArg norm he.eq_of_nhds).le.trans hh

lemma Regular.cexp [m.NeBot] (h : T.Regular i k O F) (hg : T.Growth i k O (Complex.exp ∘ F)) :
    T.Regular i k O (Complex.exp ∘ F) := by
  refine ⟨h.smooth.mono fun _ h => h.cexp,hg,(h.costs.mul hg).congr ?_⟩
  filter_upwards [h.smooth] with x hx
  exact (Gluing.dbar_exp (hx.differentiableAt one_ne_zero)).symm

lemma Regular.weighted [m.NeBot] (h : T.Regular i 0 (T.zone i) F)
    (he : ∀ᶠ x in ℛ,‖F x - T.Z i x‖ ≤ 1) (t : ℝ) :
    T.Regular i 0 (T.zone i) (weight F t) := by
  have hg : T.Growth i 0 (T.zone i) (weight F t) := by
    refine ⟨|t|,abs_nonneg _,|t|,abs_nonneg _,?_⟩
    filter_upwards [he,(T.re_large i 0).eventually_ge_atTop 0] with x hx hz
    have hv : |(F x).re - (T.Z i x).re| ≤ 1 := (Complex.abs_re_le_norm _).trans hx
    have hu : |(F x).re| ≤ (T.Z i x).re + 1 := by
      have hh := abs_sub_abs_le_abs_sub (F x).re (T.Z i x).re
      rw [abs_of_nonneg (show 0 ≤ (T.Z i x).re from hz)] at hh
      linarith
    rw [norm_weight,Real.exp_le_exp]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    linarith only [mul_le_mul_of_nonneg_left hu (abs_nonneg t)]
  exact ((Regular.const (t:ℂ)).mul h).cexp hg

lemma Regular.rephase [m.NeBot] (h : T.Regular i 0 (T.zone i) F) (he : ∀ᶠ x in ℛ,‖F x - T.Z i x‖ ≤ 1) :
    ∀ᶠ x in m,∀ (t ε : ℝ),ε ∈ Ioc (0:ℝ) 1 →
      (T.D x).Regular i ((T.D x).core i ε) (weight (sectionAt x F) t) := by
  filter_upwards [h.fixed,T.fixed he] with x hx he t ε hε
  let D := T.D x
  have hf := hx.moving.weighted (D.moving_lift he) t
  obtain ⟨_,hu⟩ := (hf.restrict (D.moving.core_zone _ _ hε)).fixed.exists
  exact hu

end Hilbert16.Flags.Layout.Moving


module

public import Hilbert16.Flags.TerminalProbe

@[expose] public section

/-! Nonnegative powers of the slowest independent scale are
admissible terminal multipliers. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Gluing Transfer
variable {α : Type*} {β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k d : ℕ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
  {q : ℕ} {Y : Type} {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
  (W : Fin (n+1) → β × ℂ → ℂ) (X : ℕ → β × ℂ → Point n Y)
  {V : Point n Y → ℂ} {S : Support} {H : ℝ → Tree n Y q} {D : Tree n Y q} {hq : q+1 ≤ n+1}



lemma primary_phase (x : β × ℂ) : T.Z 0 x = Complex.exp (L.slow 0 (T.a x.1) * Complex.exp x.2) := by
  change Complex.exp (L.path _ _ _ _) = _
  rw [L.path_rule,rule,ite_eq_right L.zero_free,ite_eq_left rfl]

lemma primary_hol (x : β × ℂ) : AnalyticAt ℂ (sectionAt x.1 (T.Z 0)) x.2 := by
  have he : sectionAt x.1 (T.Z 0) = (fun z => Complex.exp (L.slow 0 (T.a x.1) * Complex.exp z)) :=
    funext fun z => T.primary_phase (x.1,z)
  rw [he]
  exact (analyticAt_const.mul analyticAt_id.cexp).cexp

lemma primary_ne (x : β × ℂ) : T.Z 0 x ≠ 0 := Complex.exp_ne_zero _

lemma primary_inv : Tendsto (fun x => (T.Z 0 x)⁻¹) (T.points 0 (T.zone 0)) (𝓝 0) := by
  have hv : Tendsto (fun x => ‖T.Z 0 x‖) (T.points 0 (T.zone 0)) atTop :=
    tendsto_atTop_mono (fun _ => (le_abs_self _).trans (Complex.abs_re_le_norm _)) (T.re_large 0 0)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  simpa only [Function.comp_def,norm_inv] using tendsto_inv_atTop_zero.comp hv

theorem primary_pow (F : β × ℂ → ℂ) (hF : T.Regular 0 0 (T.zone 0) F) (k : ℕ) :
    T.TerminalProbe F (T.Z 0 ^ k) := by
  have hh : Subexponential (T.points 0 (T.zone 0)) (T.re 0) (T.Z 0 ^ k) := by
    intro c hc
    have he : 0 < c/((k:ℝ)+1) := by positivity
    refine ⟨0,?_⟩
    filter_upwards [T.log_small 0 0 he,(T.re_large 0 0).eventually_ge_atTop 0] with x hx hv
    change ‖Complex.exp (T.logScale 0 x)^k‖ ≤ _
    rw [norm_pow,Complex.norm_exp,← Real.exp_nat_mul,Real.exp_le_exp]
    have hd : (k:ℝ)*(c/((k:ℝ)+1)) ≤ c := by rw [← mul_div_assoc,div_le_iff₀ (by positivity)];linarith
    linarith only [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℝ) k),mul_le_mul_of_nonneg_right hd hv]
  exact ⟨hF,.of_hol (.of_forall fun x => (T.primary_hol x).pow k) (.subexponential hh),hh⟩

variable {T}

lemma regular_germ {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {f : Y → ℂ} {y : Y}
    {u : β × ℂ → Y} (hu : Tendsto u (T.points 0 (T.zone 0)) (𝓝 y))
    (he : ∀ᶠ x in T.points 0 (T.zone 0),AnalyticAt ℂ (fun z => u (x.1,z)) x.2)
    (hf : AnalyticAt ℂ f y) : T.Regular 0 0 (T.zone 0) (f ∘ u) := by
  refine .of_hol ?_ (.bounded ((hf.continuousAt.tendsto.comp hu).norm.eventually_le_const (lt_add_one _)))
  filter_upwards [he,hu.eventually hf.eventually_analyticAt] with x hx hf
  exact hf.comp_of_eq hx rfl


end Hilbert16.Flags.Layout.Moving

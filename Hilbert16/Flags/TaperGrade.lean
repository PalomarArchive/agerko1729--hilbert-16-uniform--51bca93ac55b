module

public import Hilbert16.Flags.GradedOps
public import Hilbert16.Flags.Taper
public import Mathlib.Analysis.Calculus.Deriv.Abs

@[expose] public section

/-! Derivatives of the junction interpolation cost at most
four inverse powers of the imaginary coordinate per order. -/

noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags
variable {β E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {m : Filter β} {z : β → ℂ} {A B : β → ℝ} {N : ℕ} {f g : β → ℂ → E}


namespace GradedJets

lemma fixed (P : ℂ →L[ℝ] E) (ha : ∀ᶠ x in m,1 ≤ A x) : GradedJets m A N (fun _ => ⇑P) z := by
  refine combine (.of_forall fun _ => P.contDiff.contDiffAt) ha fun k hk _ => ⟨‖P‖,?_⟩
  filter_upwards [ha] with x ha
  apply le_trans _ (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ ha))
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [← norm_iteratedFDeriv_fderiv,show fderiv ℝ P = (fun _ => P) from funext fun _ => P.fderiv]
  rcases k.eq_zero_or_pos with rfl|hk
  · rw [norm_iteratedFDeriv_zero]
  rw [iteratedFDeriv_const_of_ne hk.ne',Pi.zero_apply,norm_zero];exact norm_nonneg _

def transition (ε : ℝ) (p : ℝ × ℝ) := Real.smoothTransition (p.2/(ε*|p.1|)-1)

variable {θ : β → ℂ → ℂ} {ε : ℝ} (he : 0 < ε)
local notation "u" => (fun x => |Complex.im (z x)|⁻¹)
local notation "γ" => (fun x t => Real.cos (Complex.im (θ x t)))
include he in
lemma taper (h : GradedJets m A N θ z)
    (hb : ∀ᶠ x in m,|(z x).im| ∈ Ioc 0 1 ∧ A x ≤ 8*(u x)^3 ∧
      |(θ x (z x)).im| ≤ Real.pi/2 ∧ u x*γ x (z x) ∈ Icc 0 (20*ε)) :
    GradedJets m (fun x => (u x)^4) N (fun x t => Real.smoothTransition (γ x t/(ε*|t.im|)-1)) z := by
  have hh : GradedJets m A N γ z :=
    (h.linear imCLM).compact isCompact_Icc (fun _ _ => Real.contDiff_cos.contDiffAt)
      (hb.mono fun _ h => abs_le.mp h.2.2.1)
  have hp : ∀ᶠ x in m,1 ≤ u x := hb.mono fun _ h => (one_le_inv₀ h.1.1).mpr h.1.2
  have ha : ∀ᶠ x in m,A x ≤ 8*(u x)^3 := hb.mono fun _ h => h.2.1
  have hG := ((fixed (N:=N) (z:=z) imCLM h.large).adjust_center hp ha).pair (hh.adjust_center hp ha)
  let K := ({-1,1} : Set ℝ) ×ˢ Icc 0 (20*ε)
  have hK : IsCompact K := (isCompact_singleton.insert _).prod isCompact_Icc
  have hS (p) (hp : p ∈ K) : ContDiffAt ℝ N (transition ε) p := by
    have he' : p.1 ≠ 0 := by rcases hp.1 with h|h <;> simp only [Set.mem_singleton_iff] at * <;> rw [h] <;> norm_num
    exact Real.smoothTransition.contDiff.contDiffAt.comp _ ((contDiffAt_snd.div
      (contDiffAt_const.mul (contDiffAt_fst.abs he')) (mul_ne_zero he.ne' (abs_ne_zero.mpr he'))).sub contDiffAt_const)
  have ht : ∀ᶠ x in m,(u x*(z x).im,u x*γ x (z x)) ∈ K := by
    filter_upwards [hb] with x hx
    refine ⟨?_,hx.2.2.2⟩
    rcases lt_or_gt_of_ne (abs_pos.mp hx.1.1) with he|he
    · left;change |(z x).im|⁻¹*(z x).im = -1
      rw [abs_of_neg he,inv_neg,neg_mul,inv_mul_cancel₀ he.ne]
    right;change |(z x).im|⁻¹*(z x).im = 1
    rw [abs_of_pos he,inv_mul_cancel₀ he.ne']
  refine (hG.compact hK hS ht).congr ?_
  filter_upwards [hp] with x hx
  refine .of_forall fun w => ?_
  change Real.smoothTransition ((u x*γ x w)/(ε*|u x*w.im|)-1) = _
  rw [abs_mul,abs_of_pos (zero_lt_one.trans_le hx),mul_left_comm ε,mul_div_mul_left _ _ (by linarith : u x ≠ 0)]

end GradedJets
end Hilbert16.Flags


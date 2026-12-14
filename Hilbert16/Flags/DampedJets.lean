module

public import Hilbert16.Flags.ReadFrozen
public import Hilbert16.Flags.Freezing.Compensation

@[expose] public section

/-! Compensated costs survive the local change of
variables on a balanced transverse trial. -/

noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.Layout
open Transfer CauchyGreen
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {z : β → Point n Y} {i : Fin (n+1)} {V : β → ℝ} {r : ℝ}

def CostControl (L : Layout f l n) (m : Filter β) (i : Fin (n+1)) (z : β → Point n Y) :=
  ∀ r > 0,∀ K,∀ᶠ x in m,L.Compensation i (z x) r K

def expense (i : Fin (n+1)) (z : Point n Y) := 1+(z.1 i).re

lemma CostControl.vanishes (hc : L.CostControl m i z) (hr : 0 < r) {g : β → ℝ}
    (hv : Tendsto (expense i ∘ z) m atTop) (hg : ∀ᶠ x in m,0 ≤ g x)
    (hd : ∀ᶠ x in m,L.JetDamped i (z x) r (g x)) : Tendsto g m (𝓝 0) := by
  refine squeeze_zero' hg ?_ (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hv))
  filter_upwards [hd,hc r hr 1] with x hd hc
  generalize g x = v at hd ⊢
  cases hd with
  | zero => exact (Real.exp_pos _).le
  | cutoff j s hj ho hl hs hb =>
    refine hb.trans (Real.exp_le_exp.mpr ?_)
    simpa [expense] using neg_le_neg (hc.dominates j s hj ho hl hs).2

variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y] [CompleteSpace Y]
  {bg : Fin (n+1) → Y → ℂ} {F : Point n Y → ℂ} {S : RowFormula n Y} {q : β → ℂ → Point n Y}
  {t : β → ℂ} {C : β → ℝ}
local notation "D" => fun x => jetNorm (dbar (F ∘ q x)) (t x)

theorem CostControl.composition (hc : L.CostControl m i z) (hr : 0 < r)
    (he : ∀ᶠ x in m,z x = q x (t x)) (hb : ∀ᶠ x in m,∀ᶠ w in 𝓝 (t x),L.Balanced bg (q x w))
    (hv : Tendsto (expense i ∘ z) m atTop)
    (hg : ∀ᶠ x in m,L.FrozenAt bg i F S 2 r (C x) (z x))
    (ht : ExpJets m (expense i ∘ z) 2 (fun x => lowerPoint i ∘ q x) t)
    (ha : ∀ᶠ x in m,AnalyticAt ℂ (lowerPoint i ∘ q x) (t x)) :
    (∀ᶠ x in m, ContDiffAt ℝ 2 (F ∘ q x) (t x) ∧ L.JetDamped i (z x) (r/2) ((D) x)) ∧
      Tendsto D m (𝓝 0) := by
  obtain ⟨B,hB,h⟩ := ht.common hv
  have hh : ∀ᶠ x in m, ContDiffAt ℝ 2 (F ∘ q x) (t x) ∧ L.JetDamped i (z x) (r/2) ((D) x) := by
    filter_upwards [he,hb,hv.eventually_ge_atTop 2,hg,h,ha,hc _ (half_pos hr) (1+2*B)]
      with x he hb hv hg hs ha hc
    let v := expense i (z x)
    let H := Real.exp (B*v)
    have hu : 2 ≤ v := hv
    have hH : 1 ≤ H := Real.one_le_exp_iff.mpr (mul_nonneg hB (by linarith))
    have hf : L.FrozenAt bg i F S 2 r (C x) (q x (t x)) := he ▸ hg
    have h₁ := hf.defect ha hb hH hs
    rw [← he] at h₁
    have h₂ : H+2*H^2 ≤ Real.exp ((1+2*B)*v) := by
      have h₃ : 3 ≤ Real.exp v := by linarith [Real.add_one_le_exp v]
      have h₄ : Real.exp ((1+2*B)*v) = Real.exp v * H^2 := by
        rw [show (1+2*B)*v = v+(B*v+B*v) by ring,Real.exp_add,Real.exp_add,pow_two]
      rw [h₄]
      nlinarith only [hH,mul_le_mul_of_nonneg_right h₃ (sq_nonneg H)]
    refine ⟨hf.regular ha.restrictScalars.contDiffAt hb,hc.absorb hg.error (jetNorm_nonneg _ _) ?_⟩
    exact h₁.trans (mul_le_mul_of_nonneg_right h₂ (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  exact ⟨hh,hc.vanishes (half_pos hr) hv (.of_forall fun _ => jetNorm_nonneg _ _) (hh.mono fun _ h => h.2)⟩

end Hilbert16.Flags.Layout




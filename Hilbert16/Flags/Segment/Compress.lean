module

public import Hilbert16.Flags.TrimmedJets

@[expose] public section

/-! Compress any receding high-order interpolation request
to a cubic with a common error constant. -/

noncomputable section
open Set Filter Function Topology Complex
namespace Hilbert16.Flags.Gaussian.Request

variable {ι β : Type} [Fintype ι] {d : ℕ} {m : Filter β} {C : ℝ} {y : ι → ℝ}

theorem Receding.compress {Q : β → Request ι (d+1)} (h : Receding Q y C m) :
    Receding (Request.drop ∘ Q) y 2 m := by
  refine ⟨h.value,h.drop.jets,h.height,?_⟩
  have hu := h.jets.norm
  have hv := h.height.abs.const_mul C
  rw [norm_zero] at hu
  rw [abs_zero,mul_zero] at hv
  filter_upwards [h.accurate,hu.eventually_le_const one_pos,hv.eventually_le_const one_pos] with x hx hj hv
  change ‖(Q x).target-(Q x).drop.taylor‖ ≤ 2*|(Q x).place.im|^(d+3)
  have ht : ‖(Q x).target-(Q x).taylor‖ ≤ |(Q x).place.im|^(d+3) := by
    refine hx.trans ?_
    rw [show d+1+3=(d+3)+1 by omega,pow_succ',← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) hv
  rw [two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ht ((Q x).drop_bound hj))

end Hilbert16.Flags.Gaussian.Request

namespace Hilbert16.Flags.Layout.TargetFamily
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
    {L : Layout f l n} {B C : ℝ} {Q : β → Gaussian.Request ι d} {y : ι → ℝ}
    {bg : Fin (n+1) → (ι → ℂ) → ℂ} {P : L.TargetFamily m B (Y:=ι → ℂ)}

theorem TargetJets.cubic (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m) (hd : 2 ≤ d) :
    ∃ R : β → Gaussian.Request ι 1,P.TargetJets bg R ∧ Gaussian.Request.Receding R y 2 m := by
  induction d generalizing C with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (show 1 ≤ k by omega) with rfl|hk
    · exact ⟨_,h.drop one_pos,ht.compress⟩
    exact ih (h.drop (by omega)) ht.compress hk

end Hilbert16.Flags.Layout.TargetFamily

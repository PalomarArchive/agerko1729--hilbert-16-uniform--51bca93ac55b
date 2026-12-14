module

public import Hilbert16.Flags.SweptCore

@[expose] public section

/-! Keeping fewer interpolation jets gives additional
room for a complex correction at the same target. -/

noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.Gaussian.Request
open Complexify
variable {ι β : Type} [Fintype ι] {d : ℕ} {m : Filter β} {C : ℝ} {y : ι → ℝ}

def drop (Q : Request ι (d+1)) : Request ι d :=
  ⟨Q.place,Q.target,Q.center,fun j => Q.jets j.castSucc⟩

omit [Fintype ι] in
lemma taylor_drop (Q : Request ι (d+1)) (i : ι) :
    Q.taylor i = Q.drop.taylor i +
      TrialSegment.divided (d+3) Q.place.im • (Complex.I^(d+3) * (Q.jets (Fin.last (d+2)) i : ℂ)) := by
  unfold taylor
  rw [Fin.sum_univ_castSucc,← add_assoc]
  rfl

lemma drop_bound (Q : Request ι (d+1)) (hj : ‖Q.jets‖ ≤ 1) :
    ‖Q.taylor-Q.drop.taylor‖ ≤ |Q.place.im|^(d+3) := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have he : 1 ≤ ((d+3).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (d+3)
  have ht := (norm_le_pi_norm (Q.jets (Fin.last (d+2))) i).trans ((norm_le_pi_norm Q.jets _).trans hj)
  rw [Pi.sub_apply,taylor_drop,add_sub_cancel_left,norm_smul,norm_mul,norm_pow,norm_I,one_pow,one_mul,norm_real]
  refine (mul_le_of_le_one_right (norm_nonneg _) ht).trans ?_
  rw [TrialSegment.divided,norm_div,norm_pow,Real.norm_eq_abs,Real.norm_of_nonneg (zero_le_one.trans he)]
  exact div_le_self (by positivity) he

theorem Receding.drop {Q : β → Request ι (d+1)} (h : Receding Q y C m) :
    Receding (Request.drop ∘ Q) y (|C|+1) m := by
  refine ⟨h.value,tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mp h.jets j.castSucc,h.height,?_⟩
  have hu := h.jets.norm
  rw [norm_zero] at hu
  filter_upwards [h.accurate,hu.eventually_le_const one_pos,h.height.abs.eventually_le_const (by simp : |(0:ℝ)|<1)] with x hx hj hv
  have ht : ‖(Q x).target-(Q x).taylor‖ ≤ |C| * |(Q x).place.im|^(d+3) := by
    exact hx.trans (mul_le_mul (le_abs_self C) (pow_le_pow_of_le_one (abs_nonneg _) hv (by omega)) (by positivity) (abs_nonneg _))
  change ‖(Q x).target-(Q x).drop.taylor‖ ≤ (|C|+1)*|(Q x).place.im|^(d+3)
  rw [add_mul,one_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ht ((Q x).drop_bound hj))

end Hilbert16.Flags.Gaussian.Request

namespace Hilbert16.Flags.Layout.TargetFamily
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {B : ℝ} {Q : β → Gaussian.Request ι (d+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {P : L.TargetFamily m B (Y := ι → ℂ)}

theorem TargetJets.drop (h : P.TargetJets bg Q) (hd : 0 < d) :
    P.TargetJets bg (Gaussian.Request.drop ∘ Q) := ⟨hd,h.place,h.target,h.reach⟩

end Hilbert16.Flags.Layout.TargetFamily



module

public import Hilbert16.Flags.RateCover

@[expose] public section

/-! Escape and strict separation force embeddings of the scales to
preserve all coefficients of every dependent logarithm. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.RateMap
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {a : Frame β} {n q : ℕ}
  {L : Layout f l n} {H : Layout a m q} (R : L.RateMap H)

def carry (s : Fin (n+1) → ℝ) : Fin (q+1) → ℝ :=
  ∑ i, s i • Pi.single (R.index i) 1

def Faithful := ∀ i,L.dep i → H.coeff (R.index i) = R.carry (L.coeff i)

lemma carry_dot (s : Fin (n+1) → ℝ) (v : Fin (q+1) → ℝ) :
    (∑ j, R.carry s j * v j) = ∑ i, s i * v (R.index i) := by
  simp only [carry,Finset.sum_apply,Finset.sum_mul,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_comm]
  simp [Pi.single_apply,mul_ite,ite_mul]

variable {R}
lemma Faithful.refl : Faithful (L := L) (H := L) ⟨id,strictMono_id,fun _ h => h⟩ := by
  intro i _
  funext j
  simp [carry,Finset.sum_apply,Pi.single_apply,mul_ite]

lemma Faithful.ratio (h : R.Faithful) {i j k} (hi : L.dep i) (hj : L.dep j) (hk : L.dep k)
    (he : L.coeff i - L.coeff j = L.coeff k) :
    H.coeff (R.index i) - H.coeff (R.index j) = H.coeff (R.index k) := by
  rw [h _ hi,h _ hj,h _ hk,← he]
  simp only [carry,Pi.sub_apply,sub_smul,Finset.sum_sub_distrib]

end Hilbert16.Flags.Layout.RateMap

namespace Hilbert16.Elimination.Scales
variable {B : Box} {n : ℕ} (D : Scales B n)

lemma sum_limit_zero {a : Fin n → ℝ} {c : ℝ}
    (h : Tendsto (fun w => ∑ i, a i * D.Z i.rev w) B.ranges (𝓝 c)) : a = 0 := by
  let e := toLex (fun i : Fin n => a i.rev)
  have ht : Tendsto (D.charge e) B.ranges (𝓝 c) := by
    refine h.congr' (.of_forall fun w => ?_)
    simp only [charge,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    change _ = ∑ i : Fin n, a i.rev * D.Z i w
    simpa using (Equiv.sum_comp Fin.revPerm (fun i : Fin n => a i.rev * D.Z i w))
  have : (B.free ×ˢ 𝓝 B.b).NeBot := B.hits.neBot
  rcases lt_trichotomy 0 e with he|he|he
  · obtain ⟨w,h₁,h₂⟩ := ((D.charge_grows he _).eventually_gt_atTop (c+1) |>.and
      (ht.eventually_lt_const (lt_add_one _))).exists
    exact (lt_asymm h₁ h₂).elim
  · funext i
    have hx := congrArg (fun t : Flags.Exponent n => ofLex t i.rev) he.symm
    change a i.rev.rev = 0 at hx
    simpa using hx
  have hu := D.charge_grows (neg_pos.mpr he) B.b
  rw [D.charge_neg] at hu
  obtain ⟨w,h₁,h₂⟩ := ((hu.eventually_gt_atTop (-c+1)).and (ht.neg.eventually_lt_const (lt_add_one _))).exists
  exact (lt_asymm h₁ h₂).elim

end Hilbert16.Elimination.Scales



module

public import Hilbert16.Flags.Zone.Disc
public import Hilbert16.Flags.Zone.Shift

@[expose] public section

/-! Changes of both the ordinary background and the complex target
are measured at one common rate. -/

noncomputable section
open Function Filter Set Topology Asymptotics
namespace Hilbert16.Flags.Layout.TargetFamily
variable {α β γ Y : Type} {l : Filter α} {m : Filter β} {s : Filter γ} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B p q : ℝ} {i j : Fin (n+1)} {d : ℕ}
  {P U : L.TargetFamily m B (Y := Y)} {δ : β → ℝ}
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [l.NeBot]
  {bg : Fin (n+1) → Y → ℂ} {K : Set Y}

structure MotionGap (P U : L.TargetFamily m B (Y := Y)) (δ : β → ℝ) : Prop where
  anchor : U.anchor = P.anchor
  place : (U.place - P.place) =O[m] δ
  target : ∀ j,L.dep j → (fun x => U.background x j (U.place x) - P.background x j (P.place x)) =O[m] δ
  center : ∀ j,L.dep j → (fun x => U.background x j (U.place x).re - P.background x j (P.place x).re) =O[m] δ

variable (h : P.MotionGap U δ) (S : P.Attains bg K)
include h S
namespace MotionGap

lemma free_difference (hi : ¬ L.dep i) (hw : ∀ᶠ x in m,|(P.place x).im| * P.speed i x ≤ 2)
    (hd : Tendsto (P.speed i * δ) m (𝓝 0)) : (U.path i - P.path i) =O[m] (P.speed i * δ) := by
  have he := (isBigO_refl (P.speed i) m).mul h.place.norm_left
  obtain ⟨M,hM⟩ := S.control (B+1)
  obtain ⟨R,_,hR⟩ := (P.front.bump 1).forward_estimate M 6 1 (le_refl i)
  refine IsBigO.trans ?_ he
  refine IsBigO.of_bound 4 ?_
  filter_upwards [hR 1 one_pos,(P.front.bump 1).forward_rates M,
    P.front_lower,hw,S.rates,hM,(he.trans_tendsto hd).eventually_le_const (by norm_num : (0:ℝ)<1/8)]
    with x hx hy hl hw hr hm he
  have hz : ‖U.place x-P.place x‖ * L.rate (P.anchor x) (S.test x) i (P.place x).re ≤ 1/8 := by
    rw [hr,mul_comm];exact he
  have hm' : L.Holo ((P.front.bump 1).B x) M (S.test x) :=
    hm.on_smaller (add_le_add_left (min_le_left ..) 1)
  have hu := L.disc_step (a:=P.anchor x) (B:=P.front.B x) (fun u h => (hy _ hm' u h i).1) (hx _ hm') hl (by rw [hr]; exact hw) hz
  rw [hr] at hu
  simp only [Pi.sub_apply,path,h.anchor]
  rw [L.free_path_independent _ _ (S.test x) _ hi,L.free_path_independent _ (P.background x) (S.test x) _ hi]
  exact hu.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))

theorem path_difference (hw : ∀ᶠ x in m,|(P.place x).im| * P.speed i x ≤ 2)
    (hd : Tendsto (P.speed i * δ) m (𝓝 0)) (hj : j ≤ i) :
    (U.path j - P.path j) =O[m] (P.speed j * δ) := by
  have H := S.forward_bounds hw
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    by_cases hh : L.dep j
    · have ht (k) : (fun x => (L.coeff j k:ℂ)*(Complex.exp (U.path k x)-Complex.exp (P.path k x))) =O[m] (P.speed j * δ) := by
        by_cases hk : L.coeff j k = 0
        · simp only [hk,Complex.ofReal_zero,zero_mul];exact isBigO_zero _ _
        have hl := (L.coeff_le_child hk).trans_lt (L.child_lt hh)
        have he := hl.le.trans hj
        have hf := ih k hl he
        have hu := (H.smaller he).trans_tendsto hd
        have hv := exp_change (H.size k he) hf hu
        have hw : (P.weight k*(P.speed k*δ)) =O[m] (P.speed j * δ) := by
          rw [← mul_assoc]
          exact (H.chain j k hh hk).mul (isBigO_refl δ m)
        exact (hv.trans hw).const_mul_left _
      have he := (IsBigO.sum (s := Finset.univ) fun k _ => ht k).add ((h.target j hh).trans (H.constant j))
      refine he.congr_left fun x => ?_
      simp only [Pi.sub_apply,Finset.sum_apply,path]
      rw [L.path_rule (P.anchor x) (P.background x) j,L.path_rule (U.anchor x) (U.background x) j]
      simp only [rule,hh,ite_true,mul_sub,Finset.sum_sub_distrib]
      abel
    refine h.free_difference S hh ?_ ((H.smaller hj).trans_tendsto hd)
    filter_upwards [hw,H.sorted j hj] with x hw hs
    exact (mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans hw

end MotionGap
end Hilbert16.Flags.Layout.TargetFamily

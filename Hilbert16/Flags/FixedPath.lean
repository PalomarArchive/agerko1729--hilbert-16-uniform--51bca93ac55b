module

public import Hilbert16.Flags.UniformRate
public import Hilbert16.Flags.Ordinary

@[expose] public section

/-! # Fixed-anchor growth and the backstep -/

open Filter Function Set Asymptotics
open scoped Topology

noncomputable section

namespace Hilbert16.Flags

variable {F : ℝ → ℝ} {A : ℝ}

namespace PointRate

variable (h : ∀ u, A ≤ u → PointRate F u)
include h

theorem exp_mono : MonotoneOn (fun u => Real.exp (-u/2)*F u) (Ici A) := by
  have hd (u : ℝ) (hu : A ≤ u) : HasDerivAt (fun u => Real.exp (-u/2)*F u)
      (Real.exp (-u/2)*(deriv F u-F u/2)) u := by
    have hh := (((hasDerivAt_id u).neg.div_const 2).exp).mul (h u hu).first
    convert hh using 1
    · rfl
    simp only [id_eq,Pi.neg_apply]
    ring
  refine monotoneOn_of_deriv_nonneg (convex_Ici A)
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt) fun u hu => ?_
  rw [(hd u (interior_subset hu)).deriv]
  exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (h u (interior_subset hu)).lower)

theorem exp_growth {u v : ℝ} (hu : A ≤ u) (hv : u ≤ v) :
    Real.exp ((v-u)/2)*F u ≤ F v := by
  have hh := mul_le_mul_of_nonneg_left (exp_mono h hu (hu.trans hv) hv) (Real.exp_pos (v/2)).le
  simp only [← mul_assoc,← Real.exp_add,show v/2 + -v/2 = 0 by ring,Real.exp_zero,one_mul,
    show v/2 + -u/2 = (v-u)/2 by ring] at hh
  exact hh

theorem grows : Tendsto F atTop atTop := by
  have ha := (h A le_rfl).large
  refine tendsto_atTop.mpr fun C => ?_
  filter_upwards [eventually_ge_atTop (max A (2*C+A))] with u hu
  obtain ⟨hu,hu'⟩ := max_le_iff.mp hu
  have he := exp_growth h le_rfl hu
  have hh := Real.add_one_le_exp ((u-A)/2)
  nlinarith [Real.exp_pos ((u-A)/2)]

theorem rate_grows : Tendsto (deriv F) atTop atTop :=
  tendsto_atTop_mono' _ ((eventually_ge_atTop A).mono fun _ hu => (h _ hu).lower)
    ((grows h).atTop_div_const two_pos)

end PointRate

theorem acceleration_negligible {β : Type*} {g : Filter β} {f : β → ℝ → ℝ} {t : β → ℝ}
    (hp : ∀ᶠ a in g, PointRate (f a) (t a)) (hx : Tendsto (fun a => f a (t a)) g atTop) :
    (fun a => deriv (deriv (f a)) (t a)) =o[g] (fun a => deriv (f a) (t a)^2) := by
  have ha : (fun a => deriv (deriv (f a)) (t a)) =O[g] (fun a => f a (t a)^(9/8:ℝ)) :=
    IsBigO.of_bound' (hp.mono fun _ h => h.acceleration.trans (le_abs_self _))
  have hb : (fun a => f a (t a)) =O[g] (fun a => deriv (f a) (t a)) := by
    refine IsBigO.of_bound 2 ?_
    filter_upwards [hp] with a ha
    rw [Real.norm_of_nonneg (by linarith [ha.large]),Real.norm_of_nonneg (by linarith [ha.large,ha.lower])]
    linarith [ha.lower]
  have hs : (fun a => f a (t a)^(9/8:ℝ)) =o[g] (fun a => f a (t a)^2) := by
    have he := littleO_mul_grows (fun a => f a (t a)^(9/8:ℝ))
      ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<7/8)).comp hx)
    refine he.congr' .rfl ?_
    filter_upwards [hx.eventually_gt_atTop 0] with a ha
    simp only [Pi.mul_apply,comp_apply,← Real.rpow_add ha]
    norm_num
  exact (ha.trans_isLittleO hs).trans_isBigO (square_bigO hb)

namespace Layout

variable {α : Type*} {l : Filter α} [l.NeBot] {f : Frame α} {n : ℕ} (L : Layout f l n)
  (B M : ℝ)

theorem fixed_growth :
    ∀ᶠ a in l, ∀ b, L.Holo B M b → ∀ i,
      Tendsto (L.realPath a b i) atTop atTop ∧ Tendsto (L.rate a b i) atTop atTop ∧
        ∀ j < i, Tendsto (L.realPath a b i - L.realPath a b j) atTop atTop := by
  filter_upwards [L.forward_rates B M] with a ha b hb i
  have hi := fun u hu => (ha b hb u hu i).1
  exact ⟨PointRate.grows hi,PointRate.rate_grows hi,
    fun j hj => PointRate.grows (fun u hu => (ha b hb u hu i).2 j hj)⟩

theorem backstep (hB : 0 ≤ B) :
    ∀ᶠ a in l, ∀ b, L.Holo B M b → ∀ i,
      L.anchorLog 0 a * Real.exp (-B) ≤ L.realPath a b i (-B) ∧
        L.realPath a b i (-B) ≤ Real.exp (-B/2)*L.realPath a b i 0 := by
  filter_upwards [L.forward_rates B M] with a ha b hb i
  have h0 : L.realPath a b 0 (-B) = L.anchorLog 0 a * Real.exp (-B) := by
    rw [L.realPath_rule _ (hb.real (real_mem_window le_rfl))]
    simp [realRule,slow,L.zero_free]
  refine ⟨?_,?_⟩
  · rw [← h0]
    rcases (Fin.zero_le i).eq_or_lt with rfl | hi
    · exact le_rfl
    have hh := ((ha b hb _ le_rfl i).2 0 hi).large
    exact sub_nonneg.mp (by linarith : 0 ≤ (L.realPath a b i - L.realPath a b 0) (-B))
  have hh := PointRate.exp_growth (fun u hu => (ha b hb u hu i).1) le_rfl (neg_nonpos.mpr hB)
  have he := mul_le_mul_of_nonneg_left hh (Real.exp_pos (-B/2)).le
  simpa only [← mul_assoc,← Real.exp_add,show -B/2 + (0 - -B)/2 = 0 by ring,
    Real.exp_zero,one_mul] using he

end Layout
end Hilbert16.Flags

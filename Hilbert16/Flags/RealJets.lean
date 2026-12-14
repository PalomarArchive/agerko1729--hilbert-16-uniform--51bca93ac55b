module

public import Hilbert16.Flags.HoloJets

@[expose] public section

/-!
# Real estimates for transport

The polylogarithmic losses in the first two derivatives can be
absorbed by the eighth root of the respective logarithm or gap.
-/

open Filter Asymptotics Function Set Complex
open scoped Topology

noncomputable section

namespace Hilbert16.Flags

variable {α β : Type*} {g : Filter β} {t x d : β → ℝ} {F : VPath β} {m k : ℕ}

theorem zero_width (g : Filter β) (x : β → ℝ) : Width g 0 x := by
  rw [Width,zero_mul]
  exact isBigO_zero _ _

abbrev realPart (F : VPath β) (a : β) (u : ℝ) := (F a u).re

theorem LogJet.real (h : LogJet m g t F x) (hk : k ≤ m) :
    (fun a => iteratedDeriv k (realPart F a) (t a)) =O[g] cost x (loss x) k := by
  refine IsBigO.trans ?_ (h.bound k hk)
  refine IsBigO.of_bound' ?_
  filter_upwards [h.at_order hk] with a ha
  rw [show iteratedDeriv k (realPart F a) (t a) = _ from iteratedDeriv_re ha]
  exact abs_re_le_norm _

structure PointRate (f : ℝ → ℝ) (u : ℝ) : Prop where
  first : HasDerivAt f (deriv f u) u
  second : HasDerivAt (deriv f) (deriv (deriv f) u) u
  large : 16 ≤ f u
  lower : f u/2 ≤ deriv f u
  upper : deriv f u ≤ f u ^ (9/8:ℝ)
  acceleration : |deriv (deriv f) u| ≤ f u ^ (9/8:ℝ)

theorem LogJet.real_upper (h : LogJet m g t F x) (hx : Tendsto x g atTop) (hk : k ≤ m) :
    ∀ᶠ a in g, |iteratedDeriv k (realPart F a) (t a)| ≤ x a ^ (9/8:ℝ) := by
  have he := ((h.real hk).trans_isLittleO (cost_small hx (by norm_num : (0:ℝ)<1/8) k)).bound one_pos
  filter_upwards [he,hx.eventually_gt_atTop 0] with a he ha
  rw [show (1:ℝ)+1/8 = 9/8 by norm_num,one_mul,Real.norm_of_nonneg (Real.rpow_nonneg ha.le _)] at he
  exact he

theorem LogJet.point_rate (h : LogJet 2 g t F x) (hr : RateBounds g x d)
    (hx : ∀ a, realPart F a (t a) = x a) (hd : ∀ᶠ a in g, deriv (realPart F a) (t a) = d a) :
    ∀ᶠ a in g, PointRate (realPart F a) (t a) := by
  filter_upwards [h.smooth,hd,hr.grows.eventually_ge_atTop 16,hr.lower,
    h.real_upper hr.grows (by omega : 1 ≤ 2),h.real_upper hr.grows le_rfl] with a hf hd hg hl hu ha
  have hf' : ContDiffAt ℝ 2 (realPart F a) (t a) := reCLM.contDiff.contDiffAt.comp _ hf
  have hd' : ContDiffAt ℝ 1 (deriv (realPart F a)) (t a) := hf'.derivWithin (by norm_num)
  rw [iteratedDeriv_one] at hu
  rw [show 2=1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one] at ha
  refine ⟨(hf'.differentiableAt (by norm_num)).hasDerivAt,
    (hd'.differentiableAt one_ne_zero).hasDerivAt,?_,?_,?_,?_⟩
  · rwa [hx]
  · rwa [hx,hd]
  · rw [hx]; exact le_of_abs_le hu
  · rwa [hx]

namespace Layout

variable {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {i j : Fin (n+1)} {R : L.Ray g}

namespace Ray

theorem realPart_horizontal (R : L.Ray g) (i : Fin (n+1)) :
    realPart (R.horizontal.path i) = R.realFn i := by
  funext a u
  simp only [realPart,Slice.path,horizontal_line]
  rfl

theorem realPart_gap (R : L.Ray g) (i j : Fin (n+1)) :
    realPart (R.horizontal.path i - R.horizontal.path j) = R.realFn i - R.realFn j := by
  rw [← R.realPart_horizontal,← R.realPart_horizontal]
  rfl

theorem Slice.Bounds.real_value [l.NeBot] (b : R.horizontal.Bounds 2 i) (h : R.Smooth) :
    ∀ᶠ a in g, PointRate (R.realFn i a) (R.height a) := by
  have he : LogJet 2 g R.height (R.horizontal.path i) (R.F i) := b.value
  rw [← R.realPart_horizontal]
  refine he.point_rate (h.rates _).logRate ?_ ?_
  · rw [R.realPart_horizontal]; exact fun _ => rfl
  · rw [R.realPart_horizontal]; exact Eventually.of_forall fun _ => rfl

theorem Slice.Bounds.real_gap [l.NeBot] (b : R.horizontal.Bounds 2 i) (h : R.Smooth)
    (hj : j < i) (b' : R.horizontal.Bounds 2 j) :
    ∀ᶠ a in g, PointRate (R.realFn i a - R.realFn j a) (R.height a) := by
  have he : LogJet 2 g R.height (R.horizontal.path i - R.horizontal.path j) (R.F i - R.F j) :=
    b.gaps j hj
  change ∀ᶠ a in g, PointRate ((R.realFn i - R.realFn j) a) (R.height a)
  rw [← R.realPart_gap]
  refine he.point_rate ((h.rates _).gaps j hj) ?_ ?_
  · rw [R.realPart_gap]; exact fun _ => rfl
  · rw [R.realPart_gap]
    filter_upwards [b.real_value h,b'.real_value h] with a hi hj
    exact (hi.first.sub hj.first).deriv

theorem Smooth.adjacent_upper [l.NeBot] (h : R.Smooth) (h0 : i ≠ 0) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ a in g, R.gapD i a ≤ K * R.G i a * R.D (prev i) a := by
  obtain ⟨K,hK⟩ := (h.adjacent_rate h0).bound
  refine ⟨max 1 K,le_max_left ..,?_⟩
  filter_upwards [hK,((R.grows i).2.1 _ (prev_lt h0)).eventually_ge_atTop 0,
    (h.D_grows (prev i)).eventually_ge_atTop 0] with a ha hg hd
  have hh : 0 ≤ R.G i a * R.D (prev i) a := mul_nonneg hg hd
  rw [Pi.mul_apply,Real.norm_of_nonneg hh] at ha
  rw [mul_assoc]
  exact (le_of_abs_le ha).trans (mul_le_mul_of_nonneg_right (le_max_right ..) hh)

end Ray

variable [l.NeBot] (L) (B M : ℝ)

/-- The real estimates of (F1), uniformly on the entire ray and in the tests. -/
theorem forward_rates :
    ∀ᶠ a in l, ∀ b, L.Holo B M b → ∀ u, -B ≤ u → ∀ i,
      PointRate (L.realPath a b i) u ∧ ∀ j < i, PointRate (L.realPath a b i - L.realPath a b j) u := by
  let R := L.forward B M
  have h := L.forward_smooth B M
  have hb (i : Fin (n+1)) : R.horizontal.Bounds 2 i :=
    L.forward_bounds R.horizontal 2 (zero_width _ _)
  have hp : ∀ᶠ p in L.packets B M, ∀ i, PointRate (R.realFn i p) (R.height p) ∧
      ∀ j < i, PointRate (R.realFn i p - R.realFn j p) (R.height p) := by
    refine eventually_all.mpr fun i => ((hb i).real_value h).and (eventually_all.mpr fun j => ?_)
    by_cases hj : j < i
    · exact ((hb i).real_gap h hj (hb j)).mono fun _ he _ => he
    exact Eventually.of_forall fun _ he => (hj he).elim
  exact L.packets_iff.mp hp

theorem forward_adjacent (h0 : i ≠ 0) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ a in l, ∀ b, L.Holo B M b → ∀ u, -B ≤ u →
      L.rate a b i u - L.rate a b (prev i) u ≤
        K * (L.realPath a b i u - L.realPath a b (prev i) u) * L.rate a b (prev i) u := by
  obtain ⟨K,hK,h⟩ := (L.forward_smooth B M).adjacent_upper h0
  exact ⟨K,hK,L.packets_iff.mp h⟩

end Layout
end Hilbert16.Flags

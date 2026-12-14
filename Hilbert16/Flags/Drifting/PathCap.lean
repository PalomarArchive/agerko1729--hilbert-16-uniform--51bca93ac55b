module

public import Hilbert16.Flags.Drifting.EnvelopeJet
public import Hilbert16.Flags.Drifting.Wide

@[expose] public section

/-! Polynomial jet bounds for the scale and the side as
functions of the smooth backgrounds, uniform along the full strip. -/

noncomputable section
open Filter Function Set Complex Topology Asymptotics
open scoped Classical
namespace Hilbert16.Flags.Layout
open CauchyGreen
variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {i j k : Fin (n+1)} {w : β → ℝ} {a : α} {b : Fin (n+1) → ℂ → ℂ} {z : ℂ}

def baseJet (L : Layout f l n) (b : Fin (n+1) → ℂ → ℂ) (i : Fin (n+1)) (z : ℂ) :=
  L.biggest i fun j => jetNorm (dbar (b j)) z

namespace Ray
variable [l.NeBot] (R : L.Ray m)

def jetCover (w : β → ℝ) (i : Fin (n+1)) : JetCover (slab m w) where
  T := R.Z i ∘ Prod.fst
  grows := (R.Z_grows i).comp slab_fst
  δ := fun p => L.baseJet (R.test p.1) i (R.site p)
  nonneg _ := L.biggest_nonneg _ _
  point := R.site

lemma rate_exp (h : R.Smooth) (i : Fin (n+1)) : R.D i ≤ᶠ[m] R.Z i := by
  have ht := ((h.rates i).logRate.upper.trans (sq_exp_littleO (R.grows i).1)).bound one_pos
  filter_upwards [ht] with p hp
  change ‖R.D i p‖ ≤ 1*‖R.Z i p‖ at hp
  rw [one_mul,Real.norm_of_nonneg (R.Z_pos _ _).le] at hp
  exact le_of_abs_le hp

namespace SmoothSlab
variable {R} (h : R.SmoothSlab w i)
include h

lemma exp_cap (hj : j ≤ i) : ∀ᶠ p in slab m w,‖exp (R.logPath j p (R.site p))‖ ≤ R.Z i p.1 ^ 2 := by
  have hh := h.mono hj
  filter_upwards [hh.smooth.amplitude hh.width hh.controlled,slab_fst.eventually (R.log_order hj),
    slab_fst.eventually ((R.Z_grows i).eventually_ge_atTop 2)] with p he hj hi
  have hv : R.Z j p.1 ≤ R.Z i p.1 := Real.exp_le_exp.mpr hj
  exact he.2.trans (by nlinarith)

lemma free_cap (hj : j ≤ i) (hd : ¬ L.dep j) : (R.jetCover w i).Has (R.logPath j) := by
  have hh := h.mono hj
  have hm := (hh.smooth.angular _ hh.width hh.controlled).value.norm_bounds (R.grows j).1 hh.width 2
  refine ⟨2,?_⟩
  filter_upwards [hh.free hd,hm,hh.vertical_bound,slab_fst.eventually (R.log_order hj),
    slab_fst.eventually (R.rate_exp h.smooth j),slab_fst.eventually ((R.Z_grows i).eventually_ge_atTop 4)]
      with p ha hm hv he hr ht
  have hg : R.Z j p.1 ≤ R.Z i p.1 := Real.exp_le_exp.mpr he
  have hu : R.F j p.1 + 1 ≤ R.Z j p.1 := Real.add_one_le_exp _
  refine JetCap.analytic (show 2 ≤ R.Z i p.1 by linarith) (L.biggest_nonneg _ _) ha ?_
  have hb := opNorm_vertical (R.logPath j p) (R.site p)
  rw [dbar_eq_zero ha.differentiableAt,norm_zero,mul_zero,add_zero] at hb
  have hh : ‖R.logPath j p (R.site p)‖ ≤ 2*R.F j p.1 := hm.2.2
  change ‖R.logPath j p (R.site p)‖+‖fderiv ℝ (R.logPath j p) (R.site p)‖ ≤ R.Z i p.1^2
  nlinarith

lemma path_cap (hb : ∀ k ≤ i,L.dep k → (R.jetCover w i).Has (fun p => R.test p.1 k))
    (hj : j ≤ i) : (R.jetCover w i).Has (R.logPath j) := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    by_cases hd : L.dep j
    · have he (k) (hk : k ∈ L.sources j) : (R.jetCover w i).Has
          (fun p z => (L.coeff j k:ℂ)*exp (R.logPath k p z)) := by
        have hu := L.source_lt hd hk
        have ht := hu.le.trans hj
        exact ((ih k hu ht).exp (h.exp_cap ht)).scale _
      rw [show R.logPath j = fun p z => (∑ k ∈ L.sources j, (L.coeff j k:ℂ)*exp (R.logPath k p z)) +
        R.test p.1 j z from funext fun _ => L.path_sum hd]
      exact (JetCover.Has.sum he).add (hb j hj hd)
    exact h.free_cap hj hd

lemma side_cap (hb : ∀ k ≤ i,L.dep k → (R.jetCover w i).Has (fun p => R.test p.1 k))
    (A : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    (R.jetCover w i).Has (fun p => L.sideFn (R.anchor p.1) (R.test p.1) i A q) := by
  have hm := (h.smooth.angular _ h.width h.controlled).value.norm_bounds (R.grows i).1 h.width 2
  have he (j) (hj : j ≤ i) := (h.path_cap hb hj).exp (h.exp_cap hj)
  have ht := JetCover.Has.sum (s := Finset.Iio i) fun j hj => he j (Finset.mem_Iio.mp hj).le
  have hc := (h.path_cap hb le_rfl).correct hq (h.exp_cap le_rfl) (hm.mono fun _ hh => hh.1)
  exact ((he i le_rfl).sub (ht.scale (A:ℂ))).sub hc
end SmoothSlab
end Ray
end Hilbert16.Flags.Layout

module

public import Hilbert16.Flags.FixedPath

@[expose] public section

/-!
# Holomorphic angular bounds

This packages the estimates on a strip in the original path and
anchor variables. The jet constant is independent of the relative
error tolerance. For any finite request the constants can be
maximized over its finitely many indices and orders.
-/

open Filter Function Set Asymptotics Complex
open scoped Topology

noncomputable section

namespace Hilbert16.Flags

structure Estimate (f : ℂ → ℂ) (s : ℂ) (x d : ℝ) (k : ℕ) (K ε : ℝ) : Prop where
  analytic : AnalyticAt ℂ f s
  large : 1 ≤ x
  speed : x/2 ≤ d
  real_error : |(f s).re - x| ≤ ε
  phase_error : |(f s).im - s.im*d| ≤ ε*(|s.im| *d)
  derivative : ‖deriv f s - d‖ ≤ ε*d
  jet_bound : ‖iteratedDeriv k f s‖ ≤ K * x * Real.log x ^ (2*k)

variable {α β : Type*} {g : Filter β} {w x d t : β → ℝ} {k : ℕ}

def scan (f : β → ℂ → ℂ) (t : β → ℝ) : VPath β := fun a v => f a (point (t a) v)

theorem estimate {f : β → ℂ → ℂ} (hw : Width g w d) (hr : RateBounds g x d)
    (ha : ∀ᶠ p in slab g w, AnalyticAt ℂ (f p.1) (point (t p.1) p.2))
    (hv : Vertical g w (scan f t) x d)
    (hj : LogJet k (slab g w) Prod.snd (scan f t ∘ Prod.fst) (x ∘ Prod.fst)) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε > 0, ∀ᶠ p in slab g w,
      Estimate (f p.1) (point (t p.1) p.2) (x p.1) (d p.1) k K ε := by
  obtain ⟨K,hK⟩ := (hj.bound k le_rfl).bound
  refine ⟨max 1 K,one_pos.trans_le (le_max_left ..),fun ε he => ?_⟩
  filter_upwards [ha,hK,slab_fst.eventually (hr.grows.eventually_ge_atTop 1),
    slab_fst.eventually hr.lower,hv.phase_error he,hv.error.bound he,
    (hv.real_error hw).eventually (Icc_mem_nhds (neg_neg_of_pos he) he)]
    with p ha hj hx hd hi hs hre
  have hd0 : 0 ≤ d p.1 := by linarith
  refine ⟨ha,hx,hd,abs_le.mpr hre,?_,?_,?_⟩
  · rw [point_im]; exact hi
  · have heq : slope (scan f t) p = I * deriv (f p.1) (point (t p.1) p.2) :=
      (hasDerivAt_point ha.differentiableAt).deriv
    simpa only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,base,heq,← mul_sub,norm_mul,norm_I,
      one_mul,norm_real,Real.norm_of_nonneg hd0] using hs
  change ‖iteratedDeriv k (f p.1 ∘ point (t p.1)) p.2‖ ≤
    K * ‖x p.1 * (Real.log (x p.1)^2)^k‖ at hj
  have hp : 0 ≤ x p.1 * (Real.log (x p.1)^2)^k := by positivity
  rw [iteratedDeriv_line (point_deriv _) ha,norm_mul,norm_pow,norm_I,one_pow,one_mul,
    Real.norm_of_nonneg hp] at hj
  rw [pow_mul,mul_assoc]
  exact hj.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hp)

namespace Layout

variable {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n} {i j r : Fin (n+1)}

namespace Ray

def pathAt (R : L.Ray g) (i : Fin (n+1)) (a : β) := L.path (R.anchor a) (R.test a) i

theorem vertical_path (R : L.Ray g) (i : Fin (n+1)) :
    (R.vertical w).path i = scan (R.pathAt i) R.height ∘ Prod.fst := by
  funext p v
  simp only [Slice.path,vertical_line]
  rfl

theorem vertical_diff (R : L.Ray g) (i j : Fin (n+1)) :
    (R.vertical w).path i - (R.vertical w).path j =
      scan (R.pathAt i - R.pathAt j) R.height ∘ Prod.fst := by
  rw [vertical_path,vertical_path]
  rfl

end Ray

variable [l.NeBot] (L) (B M C : ℝ) (k : ℕ)

theorem forward_estimate (hi : i ≤ r) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε > 0, ∀ᶠ a in l, ∀ b, L.Holo B M b →
      ∀ s ∈ L.angularStrip a b r B C,
        Estimate (L.path a b i) s (L.realPath a b i s.re) (L.rate a b i s.re) k K ε := by
  let R := L.forward B M
  have h := L.forward_smooth B M
  let w := R.strip r C
  have hw : Width (L.packets B M) w (R.D i) := (h.width C r).mono (h.D_bigO hi)
  have hb := L.forward_controlled hw
  have ha := h.analytic_slab hw hb
    ((L.forward_window hw).mono fun p hp j _ hj => p.1.2.1.2.analytic _ hp j hj)
  have hd := (h.angular _ hw hb).value
  have hj := (L.forward_bounds (R.vertical w) k hw).value
  rw [R.vertical_path] at hj
  obtain ⟨K,hK,he⟩ := estimate (f := R.pathAt i) (t := R.height) hw (h.rates i).logRate
    (ha.mono fun _ ha => ha i le_rfl) hd hj
  refine ⟨K,hK,fun ε hε => ?_⟩
  filter_upwards [L.packets_iff.mp (slab_iff.mp (he ε hε))] with a ha b hb s hs
  have hh := ha b hb _ hs.1 _ hs.2
  change Estimate (L.path a b i) (point s.re s.im) _ _ _ _ _ at hh
  rwa [point_re_im] at hh

theorem forward_gap_estimate (hi : i ≤ r) (hj : j < i) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε > 0, ∀ᶠ a in l, ∀ b, L.Holo B M b →
      ∀ s ∈ L.angularStrip a b r B C,
        Estimate (L.path a b i - L.path a b j) s (L.realPath a b i s.re - L.realPath a b j s.re)
          (L.rate a b i s.re - L.rate a b j s.re) k K ε := by
  let R := L.forward B M
  have h := L.forward_smooth B M
  let w := R.strip r C
  have hw : Width (L.packets B M) w (R.D i) := (h.width C r).mono (h.D_bigO hi)
  have hb := L.forward_controlled hw
  have ha := h.analytic_slab hw hb
    ((L.forward_window hw).mono fun p hp j _ hj => p.1.2.1.2.analytic _ hp j hj)
  have hd := (h.angular _ hw hb).gaps j hj
  have hk := (L.forward_bounds (R.vertical w) k hw).gaps j hj
  rw [R.vertical_diff] at hk
  obtain ⟨K,hK,he⟩ := estimate (f := R.pathAt i - R.pathAt j) (t := R.height)
    (hw.mono (h.gap_bigO hj)) ((h.rates i).gaps j hj)
    (ha.mono fun _ ha => (ha i le_rfl).sub (ha j hj.le)) hd hk
  refine ⟨K,hK,fun ε hε => ?_⟩
  filter_upwards [L.packets_iff.mp (slab_iff.mp (he ε hε))] with a ha b hb s hs
  have hh := ha b hb _ hs.1 _ hs.2
  change Estimate (L.path a b i - L.path a b j) (point s.re s.im) _ _ _ _ _ at hh
  rwa [point_re_im] at hh

theorem forward_scale_estimate (hi : i ≤ r) :
    ∀ᶠ a in l, ∀ b, L.Holo B M b → ∀ s ∈ L.angularStrip a b r B C,
      ‖iteratedDeriv k (Complex.exp ∘ L.path a b i) s‖ ≤ Real.exp (2*L.realPath a b i s.re) := by
  let R := L.forward B M
  have h := L.forward_smooth B M
  let w := R.strip r C
  have hw : Width (L.packets B M) w (R.D i) := (h.width C r).mono (h.D_bigO hi)
  have hb := L.forward_controlled hw
  have ha := h.analytic_slab hw hb
    ((L.forward_window hw).mono fun p hp j _ hj => p.1.2.1.2.analytic _ hp j hj)
  have he := (R.vertical w).exp_bound h hw hb (L.forward_bounds (R.vertical w) k hw)
  have hh := (he.small ((R.Z_grows i).comp (R.vertical w).tends) one_pos le_rfl).bound one_pos
  rw [R.vertical_path] at hh
  have hd : ∀ᶠ p in slab (L.packets B M) w,
      ‖iteratedDeriv k (Complex.exp ∘ R.pathAt i p.1) (point (R.height p.1) p.2)‖ ≤
        Real.exp (2 * R.F i p.1) := by
    filter_upwards [ha,hh] with p ha hh
    change ‖iteratedDeriv k ((Complex.exp ∘ R.pathAt i p.1) ∘ point (R.height p.1)) p.2‖ ≤
      1 * ‖Real.exp (R.F i p.1)^(1+1:ℝ)‖ at hh
    have hc : AnalyticAt ℂ (Complex.exp ∘ R.pathAt i p.1) (point (R.height p.1) p.2) :=
      (ha i le_rfl).cexp
    rw [iteratedDeriv_line (point_deriv _) hc,norm_mul,norm_pow,norm_I,one_pow,one_mul,
      one_mul,one_add_one_eq_two,Real.rpow_two,pow_two,← Real.exp_add,← two_mul,
      Real.norm_of_nonneg (Real.exp_pos _).le] at hh
    exact hh
  filter_upwards [L.packets_iff.mp (slab_iff.mp hd)] with a ha b hb s hs
  have hh := ha b hb _ hs.1 _ hs.2
  change ‖iteratedDeriv k (Complex.exp ∘ L.path a b i) (point s.re s.im)‖ ≤ _ at hh
  rwa [point_re_im] at hh

end Layout
end Hilbert16.Flags

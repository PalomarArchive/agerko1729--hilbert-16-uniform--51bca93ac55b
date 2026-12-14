module

public import Hilbert16.Flags.Journey.Horizon
public import Hilbert16.Flags.Estimates
public import Hilbert16.Flags.UniformRate

@[expose] public section

/-! Uniform derivative estimates past moving left endpoints. -/

noncomputable section
open Function Filter Set Topology Asymptotics Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Horizon
variable {α β γ : Type*} {l : Filter α} [l.NeBot] {s₀ : Filter β} {q : Filter γ}
  {f : Frame α} {n : ℕ} {L : Layout f l n} (E : L.Horizon s₀) {i j r : Fin (n+1)}
  {M : ℝ}

theorem forward_bounds {w : E.Packet M → ℝ}
    (S : (E.forward M).Slice w q) (m : ℕ) (hw : Width (E.packets M) w ((E.forward M).D i)) :
    S.Bounds m i := by
  have h := E.forward_smooth M
  refine S.bounds h i hw (E.forward_controlled hw) (fun j _ hj => ?_)
  exact S.holo_at (B:=fun p => E.B p.1) (Eventually.of_forall fun p => ⟨p.2.1.2,p.2.2.2⟩)
    (hw.zero (h.D_grows i)) hj m

variable (M) (C : ℝ) (k : ℕ)

theorem forward_rates :
    ∀ᶠ x in s₀, let a := E.a x; let B := E.B x; ∀ b, L.Holo B M b → ∀ u, -B ≤ u → ∀ i,
      PointRate (L.realPath a b i) u ∧ ∀ j < i, PointRate (L.realPath a b i - L.realPath a b j) u := by
  let R := E.forward M
  have h := E.forward_smooth M
  have hb (i : Fin (n+1)) : R.horizontal.Bounds 2 i :=
    E.forward_bounds R.horizontal 2 (zero_width _ _)
  have hp : ∀ᶠ p in E.packets M, ∀ i, PointRate (R.realFn i p) (R.height p) ∧
      ∀ j < i, PointRate (R.realFn i p - R.realFn j p) (R.height p) := by
    refine eventually_all.mpr fun i => ((hb i).real_value h).and (eventually_all.mpr fun j => ?_)
    by_cases hj : j < i
    · exact ((hb i).real_gap h hj (hb j)).mono fun _ he _ => he
    exact Eventually.of_forall fun _ he => (hj he).elim
  exact E.packets_iff.mp hp

theorem forward_adjacent_eight (h0 : i ≠ 0) :
    ∀ᶠ x in s₀, let a := E.a x; let B := E.B x; ∀ b, L.Holo B M b → ∀ u, -B ≤ u →
      L.rate a b i u - L.rate a b (prev i) u ≤
        8 * (L.realPath a b i u - L.realPath a b (prev i) u) * L.rate a b (prev i) u :=
  E.packets_iff.mp ((E.forward_smooth M).adjacent_eight h0)

theorem forward_estimate (hi : i ≤ r) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε > 0, ∀ᶠ x in s₀, let a := E.a x; let B := E.B x; ∀ b, L.Holo B M b →
      ∀ s ∈ L.angularStrip a b r B C,
        Estimate (L.path a b i) s (L.realPath a b i s.re) (L.rate a b i s.re) k K ε := by
  let R := E.forward M
  have h := E.forward_smooth M
  let w := R.strip r C
  have hw : Width (E.packets M) w (R.D i) := (h.width C r).mono (h.D_bigO hi)
  have hb := E.forward_controlled hw
  have ha := h.analytic_slab hw hb
    ((E.forward_window hw).mono fun p hp j _ hj => p.1.2.1.2.analytic _ hp j hj)
  have hd := (h.angular _ hw hb).value
  have hj := (E.forward_bounds (R.vertical w) k hw).value
  rw [R.vertical_path] at hj
  obtain ⟨K,hK,he⟩ := estimate (f := R.pathAt i) (t := R.height) hw (h.rates i).logRate
    (ha.mono fun _ ha => ha i le_rfl) hd hj
  refine ⟨K,hK,fun ε hε => ?_⟩
  filter_upwards [E.packets_iff.mp (slab_iff.mp (he ε hε))] with x ha a B b hb s hs
  have hh := ha b hb _ hs.1 _ hs.2
  change Estimate (L.path a b i) (point s.re s.im) _ _ _ _ _ at hh
  rwa [point_re_im] at hh

theorem forward_scale_estimate (hi : i ≤ r) :
    ∀ᶠ x in s₀, let a := E.a x; let B := E.B x; ∀ b, L.Holo B M b → ∀ s ∈ L.angularStrip a b r B C,
      ‖iteratedDeriv k (Complex.exp ∘ L.path a b i) s‖ ≤ Real.exp (2*L.realPath a b i s.re) := by
  let R := E.forward M
  have h := E.forward_smooth M
  let w := R.strip r C
  have hw : Width (E.packets M) w (R.D i) := (h.width C r).mono (h.D_bigO hi)
  have hb := E.forward_controlled hw
  have ha := h.analytic_slab hw hb
    ((E.forward_window hw).mono fun p hp j _ hj => p.1.2.1.2.analytic _ hp j hj)
  have he := (R.vertical w).exp_bound h hw hb (E.forward_bounds (R.vertical w) k hw)
  have hh := (he.small ((R.Z_grows i).comp (R.vertical w).tends) one_pos le_rfl).bound one_pos
  rw [R.vertical_path] at hh
  have hd : ∀ᶠ p in slab (E.packets M) w,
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
  filter_upwards [E.packets_iff.mp (slab_iff.mp hd)] with x ha a B b hb s hs
  have hh := ha b hb _ hs.1 _ hs.2
  change ‖iteratedDeriv k (Complex.exp ∘ L.path a b i) (point s.re s.im)‖ ≤ _ at hh
  rwa [point_re_im] at hh

end Hilbert16.Flags.Layout.Horizon

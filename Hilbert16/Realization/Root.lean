module

public import Hilbert16.Realization.Chart
public import Hilbert16.Continuation.Identity

@[expose] public section

/-! Vanishing of a holomorphic root from ordinary band inputs.
The empty defect list, left frontier budget and a point surpassing
that budget are constructed on a common tail of the test. -/

noncomputable section

namespace Hilbert16.Flags.Layout.TestPath

open Set Filter Topology Gluing

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  (D : L.TestPath a b A B U p drift) {i j : Fin (n+1)} {z : ℂ} {ε δ : ℝ}

open CauchyGreen

variable {G : ℂ → ℂ} {Y : Type} [Zero Y] {R : Bands Y} {g : ℝ → ℝ}

private def emptyCosts {V : Set ℂ} (h : ∀ z ∈ V, DifferentiableAt ℂ G z) : CauchyGreen.Defects V G where
  q := 0
  support := Fin.elim0
  cost := Fin.elim0
  c := 1
  k := 1
  hc := one_pos
  hk := one_pos
  exponential := fun i => Fin.elim0 i
  defect := fun z hz => by simp [dbar_eq_zero (h z hz)]

lemma real_side (D : L.TestPath a b A B U p) (i) (z : ℂ) : ((D.band i).side.func z).re = ((D.band i).L z).re :=
  sub_eq_zero.mp (abs_nonpos_iff.mp (((D.band i).side.re_error z).trans_eq (D.zero i)))

lemma side_bound (D : L.TestPath a b A B U p) (hz : z ∈ D.zone i) :
    ((D.band i).side.func z).re ≤ Real.exp (L.realPath a b i z.re + 1) := by
  have h := D.strip i z (D.zone_sector i hz)
  rw [D.real_side,D.side]
  refine (h.upper p D.exponent).trans ?_
  have he := (le_abs_self _).trans (Complex.abs_re_le_norm (Complex.exp (L.path a b i z)))
  rw [Complex.norm_exp] at he
  exact he.trans (Real.exp_le_exp.mpr (by linarith [(abs_le.mp h.real_error).2]))

theorem root_setting_smooth (hh : ∀ᶠ z in far (D.zone i), ContDiffAt ℝ 1 G z ∧ DifferentiableAt ℂ G z) (hg : D.Growth i (D.zone i) G) :
    ∃ (S : Maximum.Setting) (X : ℝ), S.G = G ∧ DifferentiableOn ℂ S.G S.Ω ∧ S.q = 0 ∧
      IsPreconnected S.Ω ∧ (∀ᶠ u : ℝ in atTop, (u:ℂ) ∈ S.Ω ∧ (S.L u).re ≤ D.scale i u + (D.band i).δ) ∧
      0 ≤ X ∧ (∀ z ∈ frontier S.Ω, (S.L z).re ≤ X) ∧ ∃ z ∈ S.Ω, X < (S.L z).re := by
  obtain ⟨C,hc,K,_,hg⟩ := hg
  obtain ⟨d,hd⟩ := eventually_far.mp (hh.and hg)
  let c := max (-B) d
  have hm : (D.band i).b ≤ c := by rw [D.left]; exact le_max_left _ _
  let P := (D.band i).cut c hm
  have hs : P.W ⊆ D.zone i := (D.band i).narrowed c hm
  have h₀ (z) (hz : z ∈ P.W) := hd z (hs hz) ((le_max_right _ _).trans hz.1)
  have h₁ (z) (hz : z ∈ P.W) : ‖G z‖ ≤ Real.exp (C * (Complex.exp (P.f z)).re + K) := by
    change ‖G z‖ ≤ Real.exp (C * (Complex.exp ((D.band i).f z)).re + K)
    rw [D.log]
    exact (h₀ z hz).2
  let H : P.Bounds G := {
    smooth := fun z hz => (h₀ z hz).1.1.contDiffWithinAt
    C := C
    C_nonneg := hc
    Bg := K
    Bfront := K
    growth := by
      intro z hz
      have he := (le_abs_self _).trans (Complex.abs_re_le_norm (Complex.exp (P.f z)))
      rw [Complex.norm_exp] at he
      exact (h₁ z hz).trans (Real.exp_le_exp.mpr (add_le_add_left (mul_le_mul_of_nonneg_left he hc) _))
    boundary := fun z hz _ => h₁ z hz
    E := emptyCosts (fun z hz => (h₀ z hz).1.2)
    dominates := fun j => Fin.elim0 j }
  let X := Real.exp (L.realPath a b i c + 1) + 1
  have hu : ∀ᶠ u : ℝ in atTop, (u:ℂ) ∈ P.Ω ∧
      D.scale i u/2-1 ≤ (P.side.func u).re ∧ (P.side.func u).re ≤ D.scale i u + (D.band i).δ := by
    filter_upwards [eventually_gt_atTop c] with u hu
    refine ⟨P.domain.2.2.2.1 _ hu,?_⟩
    change _ ≤ ((D.band i).side.func u).re ∧ ((D.band i).side.func u).re ≤ _
    have h := D.ray_bounds i ((le_max_left _ _).trans hu.le)
    have he := abs_le.mp ((D.band i).side.re_error u)
    constructor <;> linarith [(D.band i).δ_small]
  refine ⟨H.setting,X,rfl,fun z hz => (h₀ z (P.subset_W hz)).1.2.differentiableWithinAt,
    rfl,P.domain.2.1.isPreconnected,hu.mono fun u h => ⟨h.1,h.2.2⟩,by unfold X; positivity,?_,?_⟩
  · intro z hz
    change (P.side.func z).re ≤ X
    rcases P.domain.2.2.2.2 z hz with hz' | hz'
    · rw [hz']; unfold X; positivity
    have h := D.strip i z (D.zone_sector i (hs (P.closure_W (frontier_subset_closure hz))))
    have he := (le_abs_self _).trans (Complex.abs_re_le_norm (Complex.exp (L.path a b i z)))
    rw [Complex.norm_exp] at he
    have ht : (L.path a b i z).re ≤ L.realPath a b i c + 1 := by
      have hv := (abs_le.mp h.real_error).2
      change (L.path a b i z).re - L.realPath a b i z.re ≤ 1 at hv
      rw [show z.re = c from hz'] at hv
      linarith
    have hq := (h.upper p D.exponent).trans (he.trans (Real.exp_le_exp.mpr ht))
    change (L.sideFn a b i A p z).re ≤ _ at hq
    rw [← D.side i] at hq
    change ((D.band i).side.func z).re ≤ _
    unfold X
    linarith [(abs_le.mp ((D.band i).side.re_error z)).2,(D.band i).δ_small]
  have hv : Tendsto (D.scale i) atTop atTop := Real.tendsto_exp_atTop.comp (PointRate.grows (D.rates i))
  obtain ⟨u,hu,hv⟩ := (hu.and ((hv.atTop_div_const two_pos).eventually_gt_atTop (X+1))).exists
  exact ⟨u,hu.1,show X < (P.side.func u).re by linarith [hu.2.1]⟩

theorem root_setting_drift (hh : ∀ᶠ z in far (D.zone i), AnalyticAt ℂ G z) (hg : D.Growth i (D.zone i) G) :
    ∃ (S : Maximum.Setting) (X : ℝ), S.G = G ∧ DifferentiableOn ℂ S.G S.Ω ∧ S.q = 0 ∧
      IsPreconnected S.Ω ∧ (∀ᶠ u : ℝ in atTop, (u:ℂ) ∈ S.Ω ∧ (S.L u).re ≤ D.scale i u + (D.band i).δ) ∧
      0 ≤ X ∧ (∀ z ∈ frontier S.Ω, (S.L z).re ≤ X) ∧ ∃ z ∈ S.Ω, X < (S.L z).re := by
  exact D.root_setting_smooth (hh.mono fun _ hz =>
    ⟨(hz.restrictScalars (𝕜:=ℝ)).contDiffAt,hz.differentiableAt⟩) hg

theorem root_setting (D : L.TestPath a b A B U p) (hh : ∀ᶠ z in far (D.zone i), AnalyticAt ℂ G z) (hg : D.Growth i (D.zone i) G) :
    ∃ (S : Maximum.Setting) (X : ℝ), S.G = G ∧ DifferentiableOn ℂ S.G S.Ω ∧ S.q = 0 ∧
      IsPreconnected S.Ω ∧ (∀ᶠ u : ℝ in atTop, (u:ℂ) ∈ S.Ω ∧ (S.L u).re ≤ D.scale i u) ∧
      0 ≤ X ∧ (∀ z ∈ frontier S.Ω, (S.L z).re ≤ X) ∧ ∃ z ∈ S.Ω, X < (S.L z).re := by
  simpa only [D.zero,add_zero] using D.root_setting_drift hh hg

variable {D}

/-- The inputs are all estimates on the original band functions.
No maximum setting, target bounds or glued tree is required. -/
theorem Expands.vanishingTest [Driven drift] (h : D.Expands R) (hv : R.admissible []) (hz : ∀ w, R.array w = 0)
    (hh : ∀ᶠ z in far (D.zone (Fin.last n)), AnalyticAt ℂ (R.band []) z)
    (hg : D.Growth (Fin.last n) (D.zone (Fin.last n)) (R.band []))
    (hr : ∀ᶠ u : ℝ in atTop, R.band [] u = g u) : Nonempty (Continuation.VanishingTest g) := by
  obtain ⟨S,X,hS,hhol,hq,hp,hu,hX,hfront,hin⟩ := D.root_setting_drift hh hg
  let H := D.root R hv (Regular.of_hol hh hg)
  refine ⟨{ Node := D.Node R
            Coeff := Y
            chart := D.chart R
            orders := h.allOrders
            root := H
            array := hz
            setting := S
            hol := hhol
            noDefects := hq
            connected := hp
            matchRay := ?_
            scale := ?_
            edge := X
            nonneg := hX
            boundary := hfront
            inner := hin }⟩
  · filter_upwards [hu,hr] with u hu hr
    exact ⟨hu.1,(congrFun hS _).trans hr⟩
  filter_upwards [hu] with u hu
  exact ⟨congrFun hS _,show (S.L u).re ≤ D.scale (Fin.last n) u + 1 by linarith [hu.2,(D.band (Fin.last n)).δ_small]⟩

end Hilbert16.Flags.Layout.TestPath


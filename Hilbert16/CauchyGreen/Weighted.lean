module

public import Hilbert16.CauchyGreen.Costs
public import Hilbert16.Maximum

@[expose] public section

/-! Passing growth, boundary and defect estimates to the weighted setting (§6.14). -/

noncomputable section

namespace Hilbert16.CauchyGreen

open Set Complex Filter Topology Maximum

/-- Estimates before correcting the two coordinate functions. The frontier
bound is needed on the left end and in the small strip about the old sides. -/
structure Band.Bounds (P : Band) (G : ℂ → ℂ) where
  smooth : ContDiffOn ℝ 1 G P.W
  C : ℝ
  C_nonneg : 0 ≤ C
  Bg : ℝ
  Bfront : ℝ
  growth : ∀ z ∈ P.W, ‖G z‖ ≤ Real.exp (C * Real.exp (P.f z).re + Bg)
  boundary : ∀ z ∈ P.W, z.re = P.b ∨ |(P.L z).re| ≤ P.δ →
    ‖G z‖ ≤ Real.exp (C * (Complex.exp (P.f z)).re + Bfront)
  E : Defects P.W G
  dominates : E.Dominates P.L

namespace Band.Bounds

variable {P : Band} {G : ℂ → ℂ} (A : P.Bounds G)

/-- The cost functions and their supports are unchanged. -/
def setting : Maximum.Setting where
  Ω := P.Ω
  b := P.b
  w := P.w
  ψ := P.ψ
  L := P.side.func
  Z := P.scale.func
  G := G
  geom := P.geometry
  isOpen := P.domain.1
  w_nonneg := P.width
  strip := fun z hz => ⟨hz.2.1, P.strip z hz.1⟩
  hL := P.hol_closed P.side.hol
  hZ := P.hol_closed P.scale.hol
  hG := A.smooth.mono P.subset_W
  cont := A.smooth.continuousOn.mono P.closure_W
  lowerZ := fun _ hz => P.lower_scale (P.closure_W hz)
  upperL := fun _ hz => P.upper_side (P.subset_W hz)
  sides := P.domain.2.2.2.2
  Cg := A.C
  Cg_nonneg := A.C_nonneg
  Bg := A.Bg + A.C * P.δ
  Bfront := A.Bfront + A.C * P.δ
  growth := by
    intro z hz
    refine (A.growth z (P.subset_W hz)).trans (Real.exp_le_exp.mpr ?_)
    linarith [mul_le_mul_of_nonneg_left (abs_le.mp (P.norm_scale hz.1)).1 A.C_nonneg]
  boundary := by
    intro z hz
    have hw := P.closure_W (frontier_subset_closure hz)
    have h : z.re = P.b ∨ |(P.L z).re| ≤ P.δ := by
      rcases P.domain.2.2.2.2 z hz with hs | hb
      · right
        simpa [hs] using P.side.re_error z
      · exact Or.inl hb
    refine (A.boundary z hw h).trans (Real.exp_le_exp.mpr ?_)
    have he := mul_le_mul_of_nonneg_left (abs_le.mp (P.scale.re_error z)).1 A.C_nonneg
    simp only [Function.comp_apply] at he
    linarith
  q := A.E.q
  support := A.E.support
  cost := A.E.cost
  M := A.E.M
  M_nonneg := (Real.exp_pos _).le
  defect := fun z hz => A.E.defect z (P.subset_W hz)
  half_cost := fun i _ hz hi => A.E.half i (P.subset_W hz) hi
  cost_nonneg := fun i _ hz hi => (A.E.positive i (P.subset_W hz) hi).le
  grows := by
    intro i H hH
    obtain ⟨R, hR⟩ := A.E.dominates_adjusted P.side A.dominates i H hH
    exact ⟨R, fun z hz hi hr => by linarith [hR z (P.subset_W hz) hi hr]⟩

/-- A common budget for arbitrarily receding left ends. -/
lemma prefactor_bound {b w : ℝ} (hb : b ≤ P.b) (hw : P.w ≤ w) :
    A.setting.prefactor correctionConstant A.C ≤
      Real.exp (A.Bfront + 2 * A.C) + 2 *
        (correctionConstant * (Real.exp A.C * A.E.q * A.E.M) * Real.exp (-b) * (1 + w)) := by
  have hc := correctionConstant_nonneg
  have hm : 0 ≤ A.E.M := (Real.exp_pos _).le
  have hv := P.width
  have hh := mul_le_mul_of_nonneg_left P.δ_small A.C_nonneg
  unfold Setting.prefactor Setting.mass
  change Real.exp (A.Bfront + A.C * P.δ + A.C) + 2 *
    (correctionConstant * (Real.exp A.C * A.E.q * A.E.M) * Real.exp (-P.b) * (1 + P.w)) ≤ _
  apply add_le_add
  · exact Real.exp_le_exp.mpr (by linarith [A.C_nonneg])
  · gcongr

end Band.Bounds
end Hilbert16.CauchyGreen

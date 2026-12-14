module

public import Hilbert16.Flags.Regular

@[expose] public section

/-! Exact local identity or a signed leading term for regular expressions. -/

noncomputable section
open Function Set Filter Metric Topology
namespace Hilbert16.Elimination
open Flags Flags.Generated

theorem Box.tendsto_nearby {B : Box} {Y : Type*} [TopologicalSpace Y] {f : B.X × B.Y → Y} {y : Y}
    (h : Tendsto f B.ranges (𝓝 y)) (hc : ∀ᶠ q in B.ranges, ContinuousAt f q) :
    Tendsto f B.nearby (𝓝 y) := by
  refine tendsto_def.mpr fun s hs => eventually_bind.mpr ?_
  filter_upwards [h.eventually (eventually_eventually_nhds.mpr hs),hc] with q hq ha
  exact ha.eventually hq

theorem Box.identical_of_nearby {B : Box} {f : B.Scalar} (hf : f =ᶠ[B.nearby] 0) : B.Identical f :=
  B.hits.eventually (eventually_bind.mp hf)

namespace Scales
variable {B : Box} {n : ℕ} (D : Scales B n)

def Analytic : Prop := ∀ᶠ q in B.ranges, ∀ i, AnalyticAt ℝ (D.Z i) q

theorem analytic_charge {q} (h : ∀ i, AnalyticAt ℝ (D.Z i) q) (a : Exponent n) :
    AnalyticAt ℝ (D.charge a) q :=
  Finset.analyticAt_sum _ fun i _ => (h i).const_smul

theorem analytic_monomial {q} (h : ∀ i, AnalyticAt ℝ (D.Z i) q) (a : Exponent n) :
    AnalyticAt ℝ (D.monomial a) q := (D.analytic_charge h a).neg.rexp

variable {P I : Type} [Fintype P] [Fintype I] {s : I → Exponent n}

theorem analytic_args {q} (h : ∀ i, AnalyticAt ℝ (D.Z i) q) :
    AnalyticAt ℝ (D.args s) q :=
  analyticAt_snd.prod (AnalyticAt.pi fun i => D.analytic_monomial h (s i))

theorem args_limit (hD : D.Analytic) (hs : ∀ i, 0 < s i) :
    Tendsto (D.args s) B.nearby (𝓝 (B.b,0)) :=
  Box.tendsto_nearby (tendsto_snd.prodMk_nhds (tendsto_pi_nhds.mpr fun i => D.small (hs i) B.b))
    (hD.mono fun _ h => (D.analytic_args h).continuousAt)

variable (A : Generators n P I) {F : P → Space B.Y I ℝ → ℝ}

omit [Fintype I] in
theorem generated_eq_sum : D.generated A F = ∑ p, D.monomial (A.shift p) * (F p ∘ D.args A.step) := by
  ext q
  rw [Finset.sum_apply]
  rfl

theorem generated_vanishes (hD : D.Analytic) (T : Flags.Generated.Expansion B.b F) (h : T.array A = 0) :
    D.generated A F =ᶠ[B.nearby] 0 := by
  have ht := D.args_limit hD A.pos
  filter_upwards [ht.fst_nhds.eventually (ball_mem_nhds B.b T.pos),
    (tendsto_zero_iff_norm_tendsto_zero.mp ht.snd_nhds).eventually (eventually_le_nhds T.pos)] with q hq hz
  exact T.vanishes A D.character h hq hz

variable {D} {f g : B.Scalar}

theorem Regular.analytic (hf : D.Regular f) (hD : D.Analytic) :
    ∀ᶠ q in B.nearby, AnalyticAt ℝ f q := by
  obtain ⟨P,I,hP,hI,A,F,hF,hf⟩ := hf
  have h := (D.args_limit hD A.pos).eventually (eventually_all.mpr fun p => (hF p).eventually_analyticAt)
  apply eventually_bind.mpr
  filter_upwards [hD,h.filter_mono B.ranges_le_nearby,eventually_bind.mp hf] with q ha hb he
  apply AnalyticAt.eventually_analyticAt
  apply AnalyticAt.congr _ he
  rw [generated_eq_sum]
  exact Finset.analyticAt_sum _ fun p _ =>
    (D.analytic_monomial ha _).mul ((hb p).comp (D.analytic_args ha))

def First.congr (H : D.First f) (he : f =ᶠ[B.ranges] g) : D.First g where
  order := H.order
  coeff := H.coeff
  analytic := H.analytic
  nonzero := H.nonzero
  limit := by
    filter_upwards [H.limit, Box.ordinary_near he] with y hy he
    exact hy.congr' (he.mono fun q h => by simp only [normalize,Pi.div_apply,h])

theorem Regular.order (hf : D.Regular f) (hD : D.Analytic) :
    f =ᶠ[B.nearby] 0 ∨ Nonempty (D.First f) := by
  classical
  obtain ⟨P,I,hP,hI,A,F,hF,hf⟩ := hf
  obtain ⟨T⟩ := exists_expansion hF
  by_cases h : T.array A = 0
  · exact Or.inl (hf.symm.trans (D.generated_vanishes A hD T h))
  obtain ⟨H⟩ := D.generated_first A T h
  exact Or.inr ⟨H.congr (hf.filter_mono B.ranges_le_nearby)⟩

theorem Regular.asymptotic (hf : D.Regular f) (hD : D.Analytic) : D.Asymptotic f := by
  rcases hf.order hD with hh | hh
  · left
    filter_upwards [Box.ordinary_near (hh.filter_mono B.ranges_le_nearby)] with y hy
    exact tendsto_const_nhds.congr' (hy.mono fun _ h => h.symm)
  exact Or.inr hh

end Scales
end Hilbert16.Elimination

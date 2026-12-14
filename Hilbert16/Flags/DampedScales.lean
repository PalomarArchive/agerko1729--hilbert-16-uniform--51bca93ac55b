module

public import Hilbert16.Flags.RegularInitial
public import Hilbert16.Insertion.LiftSlope

@[expose] public section

/-! Full operator norms of independent derivatives of a finite family
of positive monomials tend to zero. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.System
open Elimination Flags
variable {α I : Type} (D : System α) {e : Exponent (D.n+1)}

lemma mono_analytic (e : Exponent (D.n+1)) (p : Space D.f) : AnalyticAt ℝ (D.W.monomial e) p :=
  D.W.analytic_monomial (fun i => (D.spec i.rev).1 _) _

theorem mono_derivative (he : 0 < e) (y : Y D.f) :
    Tendsto (fderiv ℝ (D.W.monomial e)) (D.box.free ×ˢ 𝓝 y) (𝓝 0) := by
  have hc : D.W.charge e ∈ D.W.forms := D.W.forms.sum_mem (fun i _ => D.W.forms.smul_mem _ (D.W.scale_mem i))
  have h := D.damped (D.ordered tendsto_id) tendsto_snd hc (D.W.charge_grows he y) 1
  exact (Vanishes.small (Vanishes.derivative (k := 0) h)).null

variable [Fintype I]

def powers (s : I → Exponent (D.n+1)) (p : Space D.f) (i : I) := D.W.monomial (s i) p

lemma powers_analytic (s : I → Exponent (D.n+1)) (p : Space D.f) : AnalyticAt ℝ (D.powers s) p :=
  AnalyticAt.pi fun i => D.mono_analytic (s i) p

theorem powers_derivative {s : I → Exponent (D.n+1)} (hs : ∀ i, 0 < s i) (y : Y D.f) :
    Tendsto (fderiv ℝ (D.powers s)) (D.box.free ×ˢ 𝓝 y) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hh := eventually_all.mpr fun i =>
    (D.mono_derivative (hs i) y).norm.eventually_le_const (show ‖(0 : Space D.f →L[ℝ] ℝ)‖ < ε/2 by simpa using half_pos hε)
  filter_upwards [hh] with p hp
  change dist (fderiv ℝ (D.powers s) p) 0 < ε
  rw [dist_zero_right]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  have hd := hasFDerivAt_pi.mpr (fun i => (D.mono_analytic (s i) p).differentiableAt.hasFDerivAt)
  change HasFDerivAt (D.powers s) _ p at hd
  rw [hd.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le (fun v => ?_)
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (half_pos hε).le (norm_nonneg _))).mpr fun i => ?_
  exact ((fderiv ℝ (D.W.monomial (s i)) p).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hp i) (norm_nonneg _))

end Hilbert16.Insertion.System



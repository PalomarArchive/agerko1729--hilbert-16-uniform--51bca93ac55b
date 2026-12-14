module

public import Hilbert16.Flags.RootContour
public import Mathlib.Analysis.Calculus.ImplicitContDiff

@[expose] public section

/-! Stability of a simple zero under uniform holomorphic perturbations. -/

noncomputable section
open Function Set Filter Topology Metric Complex
namespace Hilbert16.Transfer.RootContour
open CompactJet
variable {b w : ℂ} {R : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {G : E × ℂ → ℂ} {a : E}

omit [CompleteSpace E] in
lemma vertical (ha : AnalyticAt ℂ G (a,b)) :
    deriv (fun t => G (a,t)) b = fderiv ℂ G (a,b) (0,1) := by
  exact (ha.differentiableAt.hasFDerivAt.comp b (hasFDerivAt_prodMk_right a b)).hasDerivAt.deriv

theorem simple_implicit (ha : AnalyticAt ℂ G (a,b)) (hz : G (a,b) = 0)
    (hd : deriv (fun t => G (a,t)) b ≠ 0) (hR : 0 < R) :
    ∃ r ∈ Ioo 0 R, ∃ v : E → ℂ, v a = b ∧ AnalyticAt ℂ v a ∧
      ∀ᶠ y in 𝓝 a, Simple b r (fun t => G (y,t)) (v y) := by
  have hi : (fderiv ℂ G (a,b) ∘L ContinuousLinearMap.inr ℂ E ℂ).IsInvertible := by
    rw [← (ha.differentiableAt.hasFDerivAt.comp b (hasFDerivAt_prodMk_right a b)).fderiv]
    exact ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hd), by
      ext
      change (1:ℂ) * deriv (fun t => G (a,t)) b = _
      rw [one_mul]; rfl⟩
  have hc : ContDiffAt ℂ ⊤ G (a,b) := ha.contDiffAt
  let v := hc.implicitFunction top_ne_bot hi
  have hv : AnalyticAt ℂ v a := (hc.contDiffAt_implicitFunction top_ne_bot hi).analyticAt
  have he : v a = b := hc.implicitFunction_apply_self top_ne_bot hi
  have hu := hc.eventually_apply_eq_iff_implicitFunction top_ne_bot hi
  rw [hz] at hu
  have hf : ∀ᶠ x in 𝓝 (a,b), fderiv ℂ G x (0,1) ≠ 0 :=
    ((ha.fderiv.continuousAt.clm_apply continuousAt_const).eventually_ne ((vertical ha) ▸ hd))
  have hj := (hu.and (ha.eventually_analyticAt.and hf))
  rw [nhds_prod_eq] at hj
  obtain ⟨P,hP,Q,hQ,hj⟩ := mem_prod_iff.mp hj
  obtain ⟨d,hd,hQ⟩ := Metric.mem_nhds_iff.mp hQ
  let r := min R d / 2
  have hr : 0 < r := half_pos (lt_min hR hd)
  have hl : r < min R d := half_lt_self (lt_min hR hd)
  refine ⟨r,⟨hr,hl.trans_le (min_le_left _ _)⟩,v,he,hv,?_⟩
  have ht : Tendsto v (𝓝 a) (𝓝 b) := he ▸ hv.continuousAt.tendsto
  filter_upwards [hP,ht.eventually (ball_mem_nhds _ hr)] with y hy hw
  have hg (t) (ht : t ∈ closedBall b r) := hj (show (y,t) ∈ P ×ˢ Q from
    ⟨hy,hQ (closedBall_subset_ball (hl.trans_le (min_le_right _ _)) ht)⟩)
  have hm := hg (v y) (ball_subset_closedBall hw)
  refine ⟨hw,(fun t ht => (hg t ht).2.1.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl),hm.1.mpr rfl,
    ?_,fun t ht hz => ((hg t ht).1.mp hz).symm⟩
  exact (vertical hm.2.1).symm ▸ hm.2.2

def disc (b : ℂ) (h : 0 ≤ R) (x : C(sphere b R,ℂ) × ℂ) : ℂ :=
  contour b h (bundle (sphere b R) (fun z : ℂ × ℂ => (z.2-z.1)⁻¹) x.2 * x.1)

lemma kernel {t : ℂ} (hw : w ∈ ball b R) (ht : t ∈ sphere b R) :
    AnalyticAt ℂ (fun z : ℂ × ℂ => (z.2-z.1)⁻¹) (w,t) := by
  refine (analyticAt_snd.sub analyticAt_fst).inv (sub_ne_zero.mpr ?_)
  change t ≠ w
  rintro rfl
  exact (mem_ball.mp hw).ne ht

theorem analytic_disc {h : 0 ≤ R} {u : C(sphere b R,ℂ)} (hw : w ∈ ball b R) :
    AnalyticAt ℂ (disc b h) (u,w) := by
  have hf := CompactJet.analytic (sphere b R) (fun _ ht => kernel hw ht)
  exact ((contour b h).analyticAt _).comp ((hf.comp_of_eq analyticAt_snd rfl).mul analyticAt_fst)

lemma disc_eq {h : 0 ≤ R} {F : ℂ → ℂ} (ha : AnalyticOnNhd ℂ F (closedBall b R))
    (hw : w ∈ ball b R) : disc b h (pool (sphere b R) F,w) = F w := by
  refine Eq.trans ?_ (cauchy ha.differentiableOn hw)
  apply congr h
  intro t ht
  rw [extend_eq _ ht,ContinuousMap.mul_apply,CompactJet.apply _ (fun _ hu => (kernel hw hu).continuousAt)]
  have hg : pool (sphere b R) F ⟨t,ht⟩ = F t :=
    ODE.substitute_apply (fun u : sphere b R => (ha _ (sphere_subset_closedBall u.property)).continuousAt) _
  rw [hg]

structure Solver (b : ℂ) (R : ℝ) (g : ℂ → ℂ) where
  r : ℝ
  pos : 0 < r
  lt : r < R
  v : C(sphere b R,ℂ) → ℂ
  value : v (pool (sphere b R) g) = b
  analytic : AnalyticAt ℂ v (pool (sphere b R) g)
  solves : ∀ᶠ u in 𝓝 (pool (sphere b R) g), ∀ F : ℂ → ℂ, AnalyticOnNhd ℂ F (closedBall b R) →
    pool (sphere b R) F = u → Simple b r F (v u)

theorem solver {g : ℂ → ℂ} (ha : AnalyticOnNhd ℂ g (closedBall b R)) (hz : g b = 0)
    (hd : deriv g b ≠ 0) (hR : 0 < R) : Nonempty (Solver b R g) := by
  let u := pool (sphere b R) g
  let G := disc b hR.le
  have he : (fun w => G (u,w)) =ᶠ[𝓝 b] g :=
    (isOpen_ball.eventually_mem (mem_ball_self hR)).mono (fun _ hw => disc_eq ha hw)
  obtain ⟨r,hr,v,hv,hh,hs⟩ := simple_implicit (a := u) (G := G) (analytic_disc (mem_ball_self hR))
    (he.self_of_nhds.trans hz) (he.deriv_eq.symm ▸ hd) hR
  refine ⟨⟨r,hr.1,hr.2,v,hv,hh,?_⟩⟩
  filter_upwards [hs] with x hx F hF he
  have hl : closedBall b r ⊆ ball b R := closedBall_subset_ball hr.2
  have ht : EqOn (fun w => G (x,w)) F (ball b R) := by
    intro w hw
    rw [← he]
    exact disc_eq hF hw
  have ha : (fun w => G (x,w)) =ᶠ[𝓝 (v x)] F :=
    (isOpen_ball.eventually_mem (hl (ball_subset_closedBall hx.mem))).mono fun _ hw => ht hw
  exact ⟨hx.mem,hF.mono (hl.trans ball_subset_closedBall),ha.self_of_nhds.symm.trans hx.zero,
    ha.deriv_eq ▸ hx.simple,fun t ht' hz => hx.unique t ht' ((ht (hl ht')).trans hz)⟩

end Hilbert16.Transfer.RootContour



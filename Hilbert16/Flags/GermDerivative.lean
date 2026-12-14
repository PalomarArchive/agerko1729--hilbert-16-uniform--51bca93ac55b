module

public import Hilbert16.Flags.GermValue

@[expose] public section

/-! Ordinary derivatives along an extra complex parameter are transfer germs. -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Layout
open Transfer CompactJet RootContour
variable {α : Type*} {X Y : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  [IsScalarTower ℝ ℂ Y] [CompleteSpace Y]
  {bg : Fin (n+1) → Y → ℂ} {y : Y}

lemma nested_eventual {A B : Type*} {m : Filter A} {k : Filter B} {P : A × B → Prop}
    (h : ∀ᶠ x in m ×ˢ k, P x) : ∀ᶠ a in m, ∀ᶠ b in k, P (a,b) := by
  obtain ⟨s,hs,t,ht,he⟩ := mem_prod_iff.mp h
  exact Filter.Eventually.mono hs fun _ ha => Filter.Eventually.mono ht fun _ hb => he ⟨ha,hb⟩

variable {b : ℂ} {r : ℝ}

private lemma kernel_ne_zero (hr : 0 < r) {t : ℂ} (ht : t ∈ sphere b r) : (t-b)^2 ≠ 0 := by
  refine pow_ne_zero 2 (sub_ne_zero.mpr ?_)
  rintro rfl
  exact hr.ne' (ht.symm.trans (dist_self _))

private lemma mean_derivative (hr : 0 < r) {H : ℂ → ℂ} (hh : AnalyticOnNhd ℂ H (closedBall b r)) :
    mean (contour b hr.le) (fun t => H t / (t-b)^2) = deriv H b := by
  have hc : ContinuousOn (fun t => H t / (t-b)^2) (sphere b r) :=
    (hh.continuousOn.mono sphere_subset_closedBall).div ((continuous_id.sub continuous_const).pow 2).continuousOn
      (fun _ ht => kernel_ne_zero hr ht)
  rw [mean_eq _ hc,integral]
  have he : (fun t => H t / (t-b)^2) = (fun t => (1 / (t-b)^2) • H t) := by
    funext t; rw [smul_eq_mul,one_div,div_eq_mul_inv,mul_comm]
  rw [he,hh.differentiableOn.deriv_eq_smul_circleIntegral hr,inv_smul_smul₀]
  exact Complex.two_pi_I_ne_zero

theorem GermValue.derivative {F : Point n (Y × ℂ) → ℂ} {g : Y × ℂ → ℂ}
    (h : L.GermValue (liftBG bg ℂ) (y,b) F g) :
    L.GermValue bg y (fun w => deriv (fun t => F (append (w,t))) b)
      (fun u => deriv (fun t => g (u,t)) b) := by
  obtain ⟨D,⟨J,hJ,hD⟩,hf,hg⟩ := h
  obtain ⟨r,hr,hj⟩ := near_disc hJ
  let H : Tree n (Y × ℂ) (n+1) := Tree.atom le_rfl 0 (fun u => (u.2-b)^2)
  have hH : L.Family (liftBG bg ℂ) J H :=
    Family.atom le_rfl (fun _ _ => (analyticAt_snd.sub analyticAt_const).pow 2)
  have hx (x) : fiber H x = fun t => (t-b)^2 := by
    funext t; simp [fiber,H,Tree.atom_root,Tree.atomFn,append]
  have hy (u) : baseFiber H u = fun t => (t-b)^2 := by funext t; simp [baseFiber,H,Tree.center_atom]
  have hn : ∀ t ∈ sphere b r, H.centerValue (y,t) ≠ 0 := by
    intro t ht
    change baseFiber H y t ≠ 0
    rw [hy]; exact kernel_ne_zero hr ht
  obtain ⟨P,hP,hp,hp'⟩ := Family.averageDivision hr (fun _ ht => hj _ (sphere_subset_closedBall ht)) hH hD hn
  refine ⟨P,hP,?_,?_⟩
  · filter_upwards [hD.analytic_fiber hj,nested_eventual (hf.comp_tendsto (L.ambient_append bg y b))] with w ha he
    rw [hp,hx,mean_derivative hr ha]
    exact Filter.EventuallyEq.deriv_eq he
  rw [nhds_prod_eq] at hg
  filter_upwards [uniform (closedBall b r) (P := fun u t => (u,t) ∈ J) hj,nested_eventual hg] with u hu he
  have ha : AnalyticOnNhd ℂ (baseFiber D u) (closedBall b r) :=
    fun _ ht => (hD.analytic_center _ (hu _ ht)).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  rw [hp',hy,mean_derivative hr ha]
  exact Filter.EventuallyEq.deriv_eq he

end Hilbert16.Flags.Layout



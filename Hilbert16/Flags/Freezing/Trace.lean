module

public import Hilbert16.Flags.Freezing.Contour
public import Hilbert16.Flags.TraceValue

@[expose] public section

/-! Actual and limiting values with frozen jets, including auxiliary derivatives by contour averaging. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type} {X Y E Z I : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  (bg : Fin (n+1) → Y → ℂ) (y : Y)

def JetTrace (F : Point n Y → ℂ) (g : Y → ℂ) := ∃ D, L.LocalJetResolved bg y D ∧
  D.root =ᶠ[L.interiorFilter bg y] F ∧ D.centerValue =ᶠ[𝓝 y] g

variable [NormedAddCommGroup E] [NormedSpace ℂ E]

def JetTraceMap (F : Point n Y → E) (g : Y → E) :=
  ∀ p : E →L[ℂ] ℂ, L.JetTrace bg y (p ∘ F) (p ∘ g)

variable {L bg y} {F G : Point n Y → ℂ} {g u : Y → ℂ}

lemma LocalJetResolved.germ {D : Tree n Y (n+1)} (h : L.LocalJetResolved bg y D) :
    L.JetTrace bg y D.root D.centerValue := ⟨D,h,.rfl,.rfl⟩

lemma JetTrace.congr (h : L.JetTrace bg y F g) (he : F =ᶠ[L.interiorFilter bg y] G) (hc : g =ᶠ[𝓝 y] u) :
    L.JetTrace bg y G u := by
  obtain ⟨D,hd,hf,hg⟩ := h
  exact ⟨D,hd,hf.trans he,hg.trans hc⟩

lemma JetTrace.trace (h : L.JetTrace bg y F g) : L.TraceValue bg y F g := by
  obtain ⟨D,hd,hh,hg⟩ := h
  exact ⟨D,hd.resolved,hh,hg⟩

lemma JetTrace.analytic (h : L.JetTrace bg y F g) : AnalyticAt ℂ g y := by
  obtain ⟨D,hd,_,he⟩ := h
  exact hd.analytic_center.congr he

lemma JetTrace.limit (h : L.JetTrace bg y F g) : Tendsto F (L.interiorFilter bg y) (𝓝 (g y)) := by
  obtain ⟨D,hd,hf,hg⟩ := h
  rw [← hg.self_of_nhds]
  exact hd.core.at_base.2.2.congr' hf

theorem JetTrace.operation [LocallyCompactSpace Y] [Fintype I] [DecidableEq I]
    {F : Point n Y → I → ℂ} {g : Y → I → ℂ} {u : (I → ℂ) → ℂ}
    (h : ∀ i, L.JetTrace bg y (fun x => F x i) (fun x => g x i)) (ha : AnalyticAt ℂ u (g y)) :
    L.JetTrace bg y (u ∘ F) (u ∘ g) := by
  choose D hd hf hg using h
  have hc : Tree.tipFeed D =ᶠ[𝓝 y] g := by
    filter_upwards [eventually_all.mpr hg] with x hx
    rw [Tree.center_feed]
    exact funext hx
  rw [← hc.self_of_nhds] at ha
  refine ⟨_,LocalJetResolved.operation hd ha,?_,?_⟩
  · rw [Tree.operation_root]
    exact (eventually_all.mpr hf).mono fun _ h => congrArg u (funext h)
  rw [Tree.center_operation]
  exact hc.fun_comp u

lemma JetTrace.apply [LocallyCompactSpace Y] (h : L.JetTrace bg y F g) {v : ℂ → ℂ} (ha : AnalyticAt ℂ v (g y)) :
    L.JetTrace bg y (v ∘ F) (v ∘ g) := by
  let p : (Unit → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj ()
  exact JetTrace.operation (F := fun x _ => F x) (g := fun x _ => g x)
    (u := v ∘ p) (fun _ => h) (ha.comp_of_eq (p.analyticAt _) rfl)

lemma JetTrace.toMap [LocallyCompactSpace Y] (h : L.JetTrace bg y F g) : L.JetTraceMap bg y F g := fun p => h.apply (p.analyticAt _)

lemma JetTraceMap.scalar (h : L.JetTraceMap bg y F g) : L.JetTrace bg y F g := h (ContinuousLinearMap.id ℂ ℂ)

theorem JetTraceMap.pi [LocallyCompactSpace Y] [Fintype I] [DecidableEq I] {F : Point n Y → I → ℂ} {g : Y → I → ℂ}
    (h : ∀ i, L.JetTrace bg y (fun x => F x i) (fun x => g x i)) :
    L.JetTraceMap bg y F g := fun p => JetTrace.operation h (p.analyticAt _)

variable [NormedAddCommGroup Z] [NormedSpace ℂ Z] {V : Point n Y → E} {v : Y → E}

lemma JetTraceMap.map (h : L.JetTraceMap bg y V v) (p : E →L[ℂ] Z) :
    L.JetTraceMap bg y (p ∘ V) (p ∘ v) := fun q => h (q.comp p)

lemma JetTrace.ordinary [IsScalarTower ℝ ℂ Y] (ha : AnalyticAt ℂ g y) :
    L.JetTrace bg y (g ∘ Prod.snd) g := by
  obtain ⟨D,hd,he,hf⟩ := LocalJetResolved.ordinary (L := L) (bg := bg) ha
  rw [← he,← hf]
  exact hd.germ

variable [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X]
  [IsScalarTower ℝ ℂ X] [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] {x : X} {r : X → Y}

theorem JetTrace.pull (h : L.JetTrace bg (r x) F g) (ha : AnalyticAt ℂ r x) :
    L.JetTrace (fun i => bg i ∘ r) x (F ∘ Prod.map id r) (g ∘ r) := by
  obtain ⟨D,hd,he,hf⟩ := h
  refine ⟨D.mapOrd r,hd.mapOrd ha,?_,?_⟩
  · rw [Tree.mapOrd_root]
    exact he.comp_tendsto (L.interiorFilter_map bg ha)
  rw [Tree.mapOrd_center]
  exact hf.comp_tendsto ha.continuousAt.tendsto

theorem JetTraceMap.pull (h : L.JetTraceMap bg (r x) V v) (ha : AnalyticAt ℂ r x) :
    L.JetTraceMap (fun i => bg i ∘ r) x (V ∘ Prod.map id r) (v ∘ r) := fun p => (h p).pull ha

end Hilbert16.Flags.Layout

open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Layout
open Transfer CompactJet RootContour
variable {α : Type} {X Y : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] [LocallyCompactSpace Y]
  {bg : Fin (n+1) → Y → ℂ} {y : Y}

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

theorem JetTrace.derivative {F : Point n (Y × ℂ) → ℂ} {g : Y × ℂ → ℂ}
    (h : L.JetTrace (liftBG bg ℂ) (y,b) F g) :
    L.JetTrace bg y (fun w => deriv (fun t => F (append (w,t))) b)
      (fun u => deriv (fun t => g (u,t)) b) := by
  obtain ⟨D,⟨J,hJ,hD⟩,hf,hg⟩ := h
  obtain ⟨r,hr,hj⟩ := near_disc hJ
  let H : Tree n (Y × ℂ) (n+1) := Tree.atom le_rfl 0 (fun u => (u.2-b)^2)
  have hH : L.JetResolved (liftBG bg ℂ) J H :=
    JetResolved.atom le_rfl (fun _ _ => (analyticAt_snd.sub analyticAt_const).pow 2)
  have hx (x) : fiber H x = fun t => (t-b)^2 := by
    funext t; simp [fiber,H,Tree.atom_root,Tree.atomFn,append]
  have hy (u) : baseFiber H u = fun t => (t-b)^2 := by funext t; simp [baseFiber,H,Tree.center_atom]
  have hn : ∀ t ∈ sphere b r, H.centerValue (y,t) ≠ 0 := by
    intro t ht
    change baseFiber H y t ≠ 0
    rw [hy]; exact kernel_ne_zero hr ht
  obtain ⟨P,hP,hp,hp'⟩ := JetResolved.averageDivision hr (fun _ ht => hj _ (sphere_subset_closedBall ht)) hH hD hn
  refine ⟨P,hP,?_,?_⟩
  · filter_upwards [CoreLimit.fiber (fun t ht => hD.limit (hj t ht)),nested_eventual (hf.comp_tendsto (L.interiorFilter_append bg y b))] with w ha he
    change AnalyticOnNhd ℂ (fiber D w) _ at ha
    rw [hp,hx,mean_derivative hr ha]
    exact Filter.EventuallyEq.deriv_eq he
  rw [nhds_prod_eq] at hg
  filter_upwards [uniform (closedBall b r) (P := fun u t => (u,t) ∈ J) hj,nested_eventual hg] with u hu he
  have ha : AnalyticOnNhd ℂ (baseFiber D u) (closedBall b r) :=
    fun _ ht => (hD.analytic_center _ (hu _ ht)).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  rw [hp',hy,mean_derivative hr ha]
  exact Filter.EventuallyEq.deriv_eq he

end Hilbert16.Flags.Layout

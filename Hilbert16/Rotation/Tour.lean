module

public import Hilbert16.Rotation.Variation

@[expose] public section

/-!
# Joint analytic return germ (§3.3)

Start at the point with section parameter r and rotate through the
parameter μ. In the return data the pair of parameters is (r,μ).
-/

open Dulac Set Filter Function
open scoped Topology

namespace Hilbert16.Rotation

noncomputable section

structure Tour (X : Plane → Plane) (C : Set Plane) where
  x : Plane
  v : Plane
  γ : ℝ → Plane
  T : ℝ
  positive : 0 < T
  initial : γ 0 = x
  final : γ T = x
  transv : det (X x) v ≠ 0
  ode : ∀ t, HasDerivAt γ (X (γ t)) t
  regular : ∀ t, X (γ t) ≠ 0
  image : range γ = C
  first : ∀ t ∈ Ioo 0 T, γ t ≠ x
  flow : Plane × ℝ → Plane
  ref : ∀ t ∈ Icc 0 T, flow (0,t) = γ t
  δ : ℝ
  hδ : 0 < δ
  run : ∀ᶠ q in 𝓝 (0 : Plane), flow (q,0) = point x v q.1 ∧
    ∀ t ∈ Ioo (-δ) (T+δ), AnalyticAt ℝ flow (q,t) ∧
      HasDerivAt (fun s => flow (q,s)) (rotate X q.2 (flow (q,t))) t
  τ : Plane → ℝ
  τ_eq : τ 0 = T
  time : AnalyticAt ℝ τ 0
  hit : ∀ᶠ q in 𝓝 (0 : Plane), det (flow (q,τ q)) v = det x v
  start_unique : ∀ᶠ w in 𝓝 ((0 : Plane),0), det (flow w) v = det x v → w.2 = 0
  end_unique : ∀ᶠ w in 𝓝 ((0 : Plane),T), det (flow w) v = det x v → w.2 = τ w.1

variable {X : Plane → Plane} {C : Set Plane}

theorem tour (ha : AnalyticOnNhd ℝ X univ) (hc : IsPeriodicOrbit X C) : Nonempty (Tour X C) := by
  have hreg := @IsPeriodicOrbit.ne_zero _ _ _ X C hc ha.contDiff
  obtain ⟨γ,hγ,hper,hn,he⟩ := hc
  have hγ' := continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt
  obtain ⟨T,hT,hp⟩ := periods_eq_zmultiples hγ' hn hper
  have hper' : Periodic γ T := show T ∈ periods γ from hp.symm ▸ AddSubgroup.mem_zmultiples T
  let x := γ 0
  have hf : γ T = x := hper'.eq
  have hi : ∀ t ∈ Ioo 0 T, γ t ≠ x := by
    have h := solution_injOn_period (ha.contDiff (n := 1)).locallyLipschitz hγ hT hp 0
    rw [zero_add] at h
    exact fun t ht e => ht.1.ne' (h ⟨ht.1.le,ht.2⟩ ⟨le_rfl,hT⟩ e)
  have hr : ∀ t, X (γ t) ≠ 0 := fun t => hreg (he ▸ mem_range_self t)
  let v := J (X x)
  have hv : det (X x) v ≠ 0 := (det_J_pos (hr 0)).ne'
  let F := fun q : ℝ × Plane => rotate X q.1 q.2
  have hd : ∀ t ∈ Icc 0 T, GermFlow.Solution F 0 γ t := by
    intro t _
    exact ⟨by simpa [F] using hγ t,analytic_rotate ha _⟩
  obtain ⟨f,U,hU,δ,hδ,href,hrun⟩ := GermFlow.analytic_along (0 : ℝ) hT.le hd
  let u := fun q : Plane => (q.2,point x v q.1)
  have hu (q) : AnalyticAt ℝ u q := analyticAt_snd.prod ((point_analytic ..).comp analyticAt_fst)
  have h₀ : u 0 = (0,γ 0) := by simp [u,x]
  let ψ := fun p : Plane × ℝ => f (u p.1,p.2)
  have heq (t) (ht : t ∈ Icc 0 T) : ψ (0,t) = γ t := by simpa [ψ,h₀] using href t ht
  have hevent : ∀ᶠ q in 𝓝 (0 : Plane), ψ (q,0) = point x v q.1 ∧
      ∀ t ∈ Ioo (-δ) (T+δ), AnalyticAt ℝ ψ (q,t) ∧
        HasDerivAt (fun s => ψ (q,s)) (rotate X q.2 (ψ (q,t))) t := by
    filter_upwards [(hu 0).continuousAt (h₀.symm ▸ hU)] with q hq
    refine ⟨(hrun _ hq).1,fun t ht => ?_⟩
    obtain ⟨han,hs,_⟩ := (hrun _ hq).2 t ht
    exact ⟨han.comp_of_eq (((hu q).comp_of_eq analyticAt_fst rfl).prod analyticAt_snd) rfl,hs⟩
  let g := fun w => det (ψ w) v
  have event (t) (ht : t ∈ Icc 0 T) (hx : γ t = x) :
      ∃ τ : Plane → ℝ, τ 0 = t ∧ AnalyticAt ℝ τ 0 ∧
        (∀ᶠ q in 𝓝 0, det (ψ (q,τ q)) v = det x v) ∧
        (∀ᶠ w in 𝓝 ((0 : Plane),t), det (ψ w) v = det x v → w.2 = τ w.1) := by
    obtain ⟨han,hs⟩ := hevent.self_of_nhds.2 t
      ⟨(neg_neg_of_pos hδ).trans_le ht.1,ht.2.trans_lt (lt_add_of_pos_right _ hδ)⟩
    have hg : AnalyticAt ℝ g (0,t) :=
      ((analyticAt_fst.comp han).mul analyticAt_const).sub ((analyticAt_snd.comp han).mul analyticAt_const)
    have hder : deriv (fun s => g (0,s)) t ≠ 0 := by
      have h := (det_deriv hs (hasDerivAt_const t v)).deriv
      simp [heq t ht,hx,det] at h
      exact h.symm ▸ hv
    obtain ⟨τ,hτ,hτa,hτe,hτu⟩ := analytic_event hg hder
    have hgx : g (0,t) = det x v := congrArg (fun y => det y v) ((heq t ht).trans hx)
    rw [hgx] at hτe hτu
    exact ⟨τ,hτ,hτa,hτe,hτu.mono fun _ h e => (h.mp e).symm⟩
  obtain ⟨τ,hτ,hτa,hτe,hτu⟩ := event T (right_mem_Icc.mpr hT.le) hf
  obtain ⟨σ,_,_,_,hσu⟩ := event 0 (left_mem_Icc.mpr hT.le) rfl
  have hu₀ : ∀ᶠ q in 𝓝 (0 : Plane), σ q = 0 := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).tendsto.eventually hσu,hevent] with q hq hs
    exact (hq (by rw [id_eq,hs.1,det_point])).symm
  refine ⟨⟨x,v,γ,T,hT,rfl,hf,hv,hγ,hr,he,hi,ψ,heq,δ,hδ,hevent,τ,hτ,hτa,hτe,?_,hτu⟩⟩
  filter_upwards [hσu,continuousAt_fst.tendsto.eventually hu₀] with w hw he
  exact fun e => (hw e).trans he

namespace Tour

variable (D : Tour X C)

theorem v_ne : D.v ≠ 0 := fun h => D.transv (by simp [h,det])

theorem interval : Icc 0 D.T ⊆ Ioo (-D.δ) (D.T+D.δ) :=
  fun _ ht => ⟨(neg_neg_of_pos D.hδ).trans_le ht.1,ht.2.trans_lt (lt_add_of_pos_right _ D.hδ)⟩

theorem analytic_flow {t : ℝ} (ht : t ∈ Icc 0 D.T) : AnalyticAt ℝ D.flow (0,t) :=
  (D.run.self_of_nhds.2 t (D.interval ht)).1

def ret (q : Plane) := coord D.x D.v (D.flow (q,D.τ q))

def disp (q : Plane) := D.ret q - q.1

theorem endpoint : ∀ᶠ q in 𝓝 (0 : Plane), D.flow (q,D.τ q) = point D.x D.v (D.ret q) :=
  D.hit.mono fun _ h => (point_coord D.v_ne h).symm

theorem ret_eq : D.ret 0 = 0 := by
  rw [ret,D.τ_eq,D.ref D.T (right_mem_Icc.mpr D.positive.le),D.final]
  simp [coord]

theorem disp_eq : D.disp 0 = 0 := by simp [disp,D.ret_eq]

theorem analytic_ret : AnalyticAt ℝ D.ret 0 := by
  have ha := D.analytic_flow (right_mem_Icc.mpr D.positive.le)
  exact (coord_analytic ..).comp (ha.comp_of_eq (analyticAt_id.prod D.time) (by rw [D.τ_eq]))

theorem analytic_disp : AnalyticAt ℝ D.disp 0 := D.analytic_ret.sub analyticAt_fst

theorem transverse (ha : AnalyticOnNhd ℝ X univ) : deriv (fun μ => D.disp (0,μ)) 0 ≠ 0 := by
  let c : ℝ → Plane := fun μ => (0,μ)
  have hc : HasDerivAt c (0,1) 0 := (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have hlim : Tendsto c (𝓝 0) (𝓝 0) := hc.continuousAt
  have h₀ := D.analytic_flow (left_mem_Icc.mpr D.positive.le)
  have hz : variation D.flow 0 = 0 := by
    have hu := h₀.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
      (hc.prodMk (hasDerivAt_const 0 (0 : ℝ))) rfl
    have he : (fun μ => D.flow (c μ,0)) =ᶠ[𝓝 0] (fun _ => D.x) :=
      (hlim.eventually D.run).mono fun _ h => h.1.trans (point_zero ..)
    exact (hu.congr_of_eventuallyEq he.symm).unique (hasDerivAt_const _ _)
  have hpos := det_variation_pos D.positive ha D.ode D.regular D.ref
    (fun t ht => D.run.mono fun _ h => h.2 t (D.interval ht)) hz
  rw [D.final] at hpos
  have hT := D.analytic_flow (right_mem_Icc.mpr D.positive.le)
  have ht := D.time.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc rfl
  let k := fderiv ℝ D.τ 0 (0,1)
  let L := fderiv ℝ D.flow (0,D.T)
  have hd : L (0,1) = X D.x := by
    have h := (Dulac.Periodic.time_derivative hT.differentiableAt).unique
      (D.run.self_of_nhds.2 D.T (D.interval (right_mem_Icc.mpr D.positive.le))).2
    simpa [D.ref D.T (right_mem_Icc.mpr D.positive.le),D.final] using h
  have hEnd := hT.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hc.prodMk ht)
    (show (0,D.T) = (c 0,D.τ (c 0)) from Prod.ext rfl D.τ_eq.symm)
  intro h
  have hret : HasDerivAt (fun μ => D.ret (c μ)) 0 0 := by
    have h' := D.analytic_ret.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc rfl
    refine h'.differentiableAt.hasDerivAt.congr_deriv ?_
    simpa only [disp,sub_zero,comp_def,c] using h
  have hp := (point_analytic D.x D.v _).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hret
  have he : (fun μ => D.flow (c μ,D.τ (c μ))) =ᶠ[𝓝 0] (fun μ => point D.x D.v (D.ret (c μ))) :=
    hlim.eventually D.endpoint
  have hL : L ((0,1),k) = 0 := (hEnd.unique (hp.congr_of_eventuallyEq he)).trans (map_zero _)
  have hk : (((0,1),k) : Plane × ℝ) = ((0,1),0) + k • (0,1) := by simp
  rw [hk,map_add,map_smul,hd] at hL
  change variation D.flow D.T + k • X D.x = 0 at hL
  rw [eq_neg_of_add_eq_zero_left hL] at hpos
  have he' : det (X D.x) (-(k • X D.x)) = 0 := by simp [det]; ring
  exact hpos.ne' he'

end Tour
end
end Hilbert16.Rotation

module

public import Hilbert16.Rotation.Tour

@[expose] public section

/-!
# First returns and simple zeros

Compactness of the elapsed-time interval and uniqueness of the two
event germs exclude earlier hits of a small local section. This
ensures that different roots give different geometric orbits.
-/

open Dulac Set Filter Function
open scoped Topology

namespace Hilbert16.Rotation.Tour

noncomputable section

variable {X : Plane → Plane} {C : Set Plane} (D : Tour X C)

private theorem uniform_arc {A : Type*} [TopologicalSpace A] {a : A} {τ : A → ℝ}
    (ha : ContinuousAt τ a) (hp : 0 < τ a) {P : A → ℝ → Prop}
    (h : ∀ t ∈ Icc 0 (τ a), ∀ᶠ w in 𝓝 (a,t), P w.1 w.2) :
    ∀ᶠ q in 𝓝 a, ∀ t ∈ Icc 0 (τ q), P q t := by
  have hu : ∀ᶠ q in 𝓝 a, ∀ b ∈ Icc (0:ℝ) 1, P q (b*τ q) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro b hb
    have ht : b*τ a ∈ Icc 0 (τ a) := ⟨mul_nonneg hb.1 hp.le, mul_le_of_le_one_left hp.le hb.2⟩
    have hh : ContinuousAt (fun w : A × ℝ => (w.1,w.2*τ w.1)) (a,b) :=
      continuousAt_fst.prodMk (continuousAt_snd.mul (ha.comp continuousAt_fst))
    exact hh.tendsto.eventually (h _ ht)
  filter_upwards [hu,ha (Ioi_mem_nhds hp)] with q hq hp'
  intro t ht
  change 0 < τ q at hp'
  simpa only [div_mul_cancel₀ _ hp'.ne'] using
    hq (t/τ q) ⟨div_nonneg ht.1 hp'.le,(div_le_one hp').mpr ht.2⟩

theorem no_early : ∀ᶠ p in 𝓝 ((0 : Plane), (0 : ℝ)),
    ∀ t ∈ Ioo 0 (D.τ p.1), D.flow (p.1,t) ≠ point D.x D.v p.2 := by
  let τ := fun p : Plane × ℝ => D.τ p.1
  have hτ : τ (0,0) = D.T := D.τ_eq
  have hc : ContinuousAt τ (0,0) := D.time.continuousAt.comp_of_eq continuousAt_fst rfl
  let P := fun (p : Plane × ℝ) t =>
    t ∈ Ioo 0 (τ p) → D.flow (p.1,t) ≠ point D.x D.v p.2
  have he : ∀ᶠ p in 𝓝 ((0 : Plane), (0 : ℝ)), ∀ t ∈ Icc 0 (τ p), P p t := by
    apply uniform_arc hc (hτ.symm ▸ D.positive)
    rw [hτ]
    intro t ht
    let f := fun w : (Plane × ℝ) × ℝ => (w.1.1,w.2)
    have hf : ContinuousAt f ((0,0),t) := continuousAt_fst.fst.prodMk continuousAt_snd
    rcases ht.1.eq_or_lt with rfl|h₀
    · filter_upwards [hf.tendsto.eventually D.start_unique] with w hw ha he
      apply ha.1.ne'
      exact hw ((congrArg (fun z => det z D.v) he).trans (det_point ..))
    rcases ht.2.eq_or_lt with rfl|hT
    · filter_upwards [hf.tendsto.eventually D.end_unique] with w hw ha he
      apply ha.2.ne
      exact hw ((congrArg (fun z => det z D.v) he).trans (det_point ..))
    let k := fun w : (Plane × ℝ) × ℝ => D.flow (f w) - point D.x D.v w.1.2
    have hk : ContinuousAt k ((0,0),t) :=
      ((D.analytic_flow ht).continuousAt.comp_of_eq hf rfl).sub
        ((point_analytic ..).continuousAt.comp continuousAt_fst.snd)
    have hn : k ((0,0),t) ≠ 0 := by
      simpa [k,f,D.ref t ht,sub_ne_zero] using D.first t ⟨h₀,hT⟩
    filter_upwards [hk.eventually_ne hn] with w hw _ h
    exact hw (sub_eq_zero.mpr h)
  exact he.mono fun _ h t ht => h t (Ioo_subset_Icc_self ht) ht

def path (μ : ℝ) (p : Plane) := D.flow ((p.1,μ),p.2)

def orbit (q : Plane) := (fun t => D.flow (q,t)) '' Ico 0 (D.τ q)

theorem inside {U : Set Plane} (ho : IsOpen U) (hu : C ⊆ U) :
    ∀ᶠ q in 𝓝 (0 : Plane), D.orbit q ⊆ U := by
  have he : ∀ᶠ q in 𝓝 (0 : Plane), ∀ t ∈ Icc 0 (D.τ q), D.flow (q,t) ∈ U := by
    apply uniform_arc D.time.continuousAt (D.τ_eq.symm ▸ D.positive)
    rw [D.τ_eq]
    intro t ht
    have hm : D.flow (0,t) ∈ U := by rw [D.ref t ht]; exact hu (D.image.subset (mem_range_self t))
    exact (D.analytic_flow ht).continuousAt (ho.mem_nhds hm)
  filter_upwards [he] with q hq
  rintro _ ⟨t,ht,rfl⟩
  exact hq _ (Ico_subset_Icc_self ht)

def Runs (p : Plane) : Prop :=
  Travels (rotate X p.2) (point D.x D.v) (D.path p.2) (fun a => D.τ (a,p.2)) p.1 ∧
    D.flow (p,D.τ p) = point D.x D.v (D.ret p) ∧
    det (rotate X p.2 (point D.x D.v p.1)) D.v ≠ 0

theorem runs (ha : AnalyticOnNhd ℝ X univ) : ∀ᶠ q in 𝓝 (0 : Plane), D.Runs q := by
  let k := fun q : Plane => rotate X q.2 (point D.x D.v q.1)
  have hk : ContinuousAt k 0 := (analytic_rotate ha _).continuousAt.comp
    (continuousAt_snd.prodMk ((point_analytic ..).continuousAt.comp continuousAt_fst))
  have htr : ∀ᶠ q in 𝓝 (0 : Plane), det (k q) D.v ≠ 0 :=
    ((hk.fst.mul continuousAt_const).sub (hk.snd.mul continuousAt_const)).eventually_ne
      (by simpa [k,det] using D.transv)
  have hτ : D.τ 0 ∈ Ioo 0 (D.T+D.δ) := by
    rw [D.τ_eq]; exact ⟨D.positive,lt_add_of_pos_right _ D.hδ⟩
  filter_upwards [D.run,D.endpoint,D.time.eventually_analyticAt,htr,
    D.time.continuousAt (isOpen_Ioo.mem_nhds hτ)] with q hq he ht hn hτ'
  have hh : Icc 0 (D.τ q) ⊆ Ioo (-D.δ) (D.T+D.δ) :=
    fun _ h => ⟨(neg_neg_of_pos D.hδ).trans_le h.1,h.2.trans_lt hτ'.2⟩
  refine ⟨⟨hτ'.1,ht.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl,hq.1,?_,?_⟩,he,hn⟩
  · exact fun t h => (hq.2 _ (hh h)).1.comp_of_eq
      ((analyticAt_fst.prod analyticAt_const).prod analyticAt_snd) rfl
  exact fun t h => (hq.2 _ (hh h)).2

theorem periodic {p : Plane} (hr : D.Runs p) (hz : D.disp p = 0) :
    IsPeriodicOrbit (rotate X p.2) (D.orbit p) := by
  have he : D.ret p = p.1 := sub_eq_zero.mp hz
  exact hr.1.closed (hr.2.1.trans (congrArg _ he)) (fun h => hr.2.2 (by simp [h,det]))

theorem point_mem {p : Plane} (hr : D.Runs p) : point D.x D.v p.1 ∈ D.orbit p :=
  ⟨0,⟨le_rfl,hr.1.pos⟩,hr.1.start⟩

theorem only_point (ha : AnalyticOnNhd ℝ X univ) :
    ∀ᶠ p in 𝓝 ((0 : Plane),(0 : ℝ)), point D.x D.v p.2 ∈ D.orbit p.1 → p.2 = p.1.1 := by
  filter_upwards [D.no_early,continuousAt_fst.tendsto.eventually (D.runs ha)] with p he hr
  rintro ⟨t,ht,h⟩
  rcases ht.1.eq_or_lt with rfl|hp
  · exact point_injective D.v_ne (h.symm.trans hr.1.start)
  exact (he _ ⟨hp,ht.2⟩ h).elim

theorem isolated (ha : AnalyticOnNhd ℝ X univ) (hc : IsLimitCycle X C) :
    ∀ᶠ r in 𝓝 (0 : ℝ), D.disp (r,0) = 0 → r = 0 := by
  obtain ⟨U,ho,hu,hi⟩ := hc.2
  have hl : Tendsto (fun r : ℝ => (r,0)) (𝓝 0) (𝓝 (0 : Plane)) :=
    (continuousAt_id.prodMk continuousAt_const).tendsto
  filter_upwards [hl.eventually (D.runs ha),hl.eventually (D.inside ho hu),
    (hl.prodMk_nhds tendsto_const_nhds).eventually (D.only_point ha)] with r hr hm he hz
  have hp := D.periodic hr hz
  rw [rotate_zero] at hp
  have horb := hi _ hp hm
  symm
  apply he
  rw [point_zero,horb,← D.initial]
  exact D.image.subset (mem_range_self 0)

theorem hyperbolic (ha : AnalyticOnNhd ℝ X univ) :
    ∀ᶠ q in 𝓝 (0 : Plane), D.disp q = 0 → deriv (fun r => D.disp (r,q.2)) q.1 ≠ 0 →
      IsHyperbolicOrbit (rotate X q.2) (D.orbit q) := by
  have hl : Tendsto (fun q : Plane => (q,q.1)) (𝓝 0) (𝓝 ((0 : Plane),(0 : ℝ))) :=
    (continuousAt_id.prodMk continuousAt_fst).tendsto
  filter_upwards [eventually_eventually_nhds.mpr (D.runs ha),D.analytic_ret.eventually_analyticAt,
    hl.eventually (eventually_eventually_nhds.mpr D.no_early)] with q hr ha' he hz hder
  let R := fun r => D.ret (r,q.2)
  have hR : AnalyticAt ℝ R q.1 := ha'.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  have hd : deriv R q.1 ≠ 1 := by
    have hh := (hR.differentiableAt.hasDerivAt.sub (hasDerivAt_id' q.1)).deriv
    exact sub_ne_zero.mp (hh ▸ hder)
  refine ⟨D.periodic hr.self_of_nhds hz,D.x,D.v,q.1,D.path q.2,(fun a => D.τ (a,q.2)),R,
    hr.self_of_nhds.2.2,sub_eq_zero.mp hz,hR,hd,rfl,?_,?_⟩
  · have hl' : Tendsto (fun a => (a,q.2)) (𝓝 q.1) (𝓝 q) :=
      (continuousAt_id.prodMk continuousAt_const).tendsto
    exact (hl'.eventually hr).mono fun _ h => ⟨h.1,h.2.1⟩
  have hh : Tendsto (fun p : Plane => ((p.1,q.2),p.2)) (𝓝 (q.1,q.1)) (𝓝 (q,q.1)) :=
    ((continuousAt_fst.prodMk continuousAt_const).prodMk continuousAt_snd).tendsto
  exact hh.eventually he

end
end Hilbert16.Rotation.Tour

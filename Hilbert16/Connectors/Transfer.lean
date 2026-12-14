module

public import Dulac.Dynamics.Passage

@[expose] public section

/-!
# The uniform real analytic connector (Lemma 12.39)

Work on a sufficiently small fixed polydisc around the zero
coefficients and zero input. Unlike the quantitative complex
construction, the radius here is existential. The physical
normalization can be made small enough for any positive radius.
-/

namespace Hilbert16.Connector

open Dulac Filter Set
open scoped Topology

noncomputable section

abbrev Mon (d : ℕ) := Fin (d+1) × Fin (d+1)

abbrev Coeff (d : ℕ) := Mon d → ℝ

abbrev Data (d : ℕ) := Coeff d × Coeff d

variable {d : ℕ}

def val (p : Coeff d) (z : Plane) :=
  ∑ i, p i * z.1 ^ i.1.val * z.2 ^ i.2.val

@[simp] theorem val_zero (z : Plane) : val (0 : Coeff d) z = 0 := by simp [val]

theorem analytic_val (z : Coeff d × Plane) :
    AnalyticAt ℝ (fun q : Coeff d × Plane => val q.1 q.2) z := by
  apply Finset.analyticAt_fun_sum
  intro i _
  exact ((((ContinuousLinearMap.proj i : Coeff d →L[ℝ] ℝ).analyticAt _).comp analyticAt_fst).mul
    ((analyticAt_fst.comp analyticAt_snd).fun_pow _)).mul
      ((analyticAt_snd.comp analyticAt_snd).fun_pow _)

def den (p : Data d) (z : Plane) := 1 + val p.1 z

def num (p : Data d) (z : Plane) := val p.2 z

def velocity (p : Data d × Plane) : Plane := (1,num p.1 p.2 / den p.1 p.2)

theorem analytic_den (p : Data d × Plane) : AnalyticAt ℝ (fun q : Data d × Plane => den q.1 q.2) p :=
  analyticAt_const.add ((analytic_val _).comp ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd))

theorem analytic_velocity (p : Data d × Plane) (h : den p.1 p.2 ≠ 0) : AnalyticAt ℝ velocity p :=
  analyticAt_const.prod (((analytic_val _).comp
    ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)).div (analytic_den _) h)

/-- The coefficient and input bounds in the physical system are taken
strictly smaller than this common radius. -/
structure Transfer (d : ℕ) where
  radius : ℝ
  pos : 0 < radius
  z : (Data d × ℝ) × ℝ → ℝ
  initial : ∀ p, ‖p‖ < radius → z (p,0) = p.2
  analytic : ∀ p, ‖p‖ < radius → ∀ s ∈ Icc 0 1, AnalyticAt ℝ z (p,s)
  bound : ∀ p, ‖p‖ < radius → ∀ s ∈ Icc 0 1, |z (p,s)| < 1/2
  regular : ∀ p, ‖p‖ < radius → ∀ s ∈ Icc 0 1, 1/2 < den p.1 (s,z (p,s))
  ode : ∀ p, ‖p‖ < radius → ∀ s ∈ Icc 0 1,
    HasDerivAt (fun t => z (p,t)) (num p.1 (s,z (p,s)) / den p.1 (s,z (p,s))) s

theorem transfer (d : ℕ) : Nonempty (Transfer d) := by
  let u := fun s : ℝ => (s,(0:ℝ))
  have hsol : ∀ s ∈ Icc (0:ℝ) 1, GermFlow.Solution velocity (0:Data d) u s := by
    intro s _
    refine ⟨?_,analytic_velocity _ (by simp [den])⟩
    have he : velocity ((0:Data d),u s) = (1,0) := by simp [velocity,num]
    rw [he]
    exact (hasDerivAt_id' s).prodMk (hasDerivAt_const _ _)
  obtain ⟨ψ,U,hU,δ,hδ,href,hr⟩ := GermFlow.analytic_along (0:Data d) zero_le_one hsol
  let k := fun p : Data d × ℝ => (p.1,((0:ℝ),p.2))
  have hk (p) : AnalyticAt ℝ k p := analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd)
  let f := fun q : (Data d × ℝ) × ℝ => ψ (k q.1,q.2)
  let z := fun q => (f q).2
  have he : ∀ᶠ p in 𝓝 (0:Data d × ℝ), f (p,0) = (0,p.2) ∧ ∀ s ∈ Icc 0 1,
      AnalyticAt ℝ f (p,s) ∧ HasDerivAt (fun t => f (p,t)) (velocity (p.1,f (p,s))) s := by
    filter_upwards [(hk 0).continuousAt hU] with p hp
    refine ⟨(hr _ hp).1,fun s hs => ?_⟩
    have hs' : s ∈ Ioo (-δ) (1+δ) := ⟨(neg_neg_of_pos hδ).trans_le hs.1,
      hs.2.trans_lt (lt_add_of_pos_right _ hδ)⟩
    obtain ⟨ha,hd,_⟩ := (hr _ hp).2 _ hs'
    exact ⟨ha.comp_of_eq (((hk _).comp analyticAt_fst).prod analyticAt_snd) rfl,hd⟩
  have hb : ∀ᶠ p in 𝓝 (0:Data d × ℝ), ∀ s ∈ Icc (0:ℝ) 1,
      |z (p,s)| < 1/2 ∧ 1/2 < den p.1 (f (p,s)) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro s hs
    have h : f (0,s) = (s,0) := href s hs
    have hc := (he.self_of_nhds.2 _ hs).1.continuousAt
    have hd := (analytic_den _).continuousAt.comp (continuousAt_fst.fst.prodMk hc)
    exact (hc.snd.abs.eventually_lt continuousAt_const (by simp [h])).and
      (continuousAt_const.eventually_lt hd (by simp [den]; norm_num))
  obtain ⟨r,hp,hu⟩ := Metric.eventually_nhds_iff.mp (he.and hb)
  have hall {p : Data d × ℝ} (h : ‖p‖ < r) := hu (show dist p 0 < r by simpa using h)
  have hf {p : Data d × ℝ} (h : ‖p‖ < r) (s : ℝ) (hs : s ∈ Icc 0 1) : f (p,s) = (s,z (p,s)) := by
    let g := fun t => (f (p,t)).1 - t
    have hd (t) (ht : t ∈ Icc 0 1) : HasDerivAt g 0 t := by
      have h' := ((hall h).1.2 _ ht).2.hasFDerivAt.fst.hasDerivAt
      refine (h'.sub (hasDerivAt_id' t)).congr_deriv ?_
      simp [velocity]
    have hh := constant_of_derivWithin_zero (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc zero_lt_one t (Ico_subset_Icc_self ht))) s hs
    have hz : g 0 = 0 := by simp [g,(hall h).1.1]
    exact Prod.ext (sub_eq_zero.mp (hh.trans hz)) rfl
  refine ⟨⟨r,hp,z,fun p h => congrArg Prod.snd (hall h).1.1,
    fun p h s hs => analyticAt_snd.comp ((hall h).1.2 _ hs).1,
    fun p h s hs => ((hall h).2 _ hs).1,?_,?_⟩⟩
  · intro p h s hs
    rw [← hf h s hs]
    exact ((hall h).2 _ hs).2
  intro p h s hs
  have hh := ((hall h).1.2 _ hs).2.hasFDerivAt.snd.hasDerivAt
  simpa [velocity,hf h s hs] using hh

end
end Hilbert16.Connector

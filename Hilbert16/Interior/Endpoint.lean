module

public import Hilbert16.Interior.Control

@[expose] public section

/-!
# The analytic endpoint as a function of independent arguments (Lemma 13.2)

The endpoint is defined by the IVP itself. It is analytic
jointly in the input and all independent parameters wherever
there is a solution along which the field is jointly analytic.
This includes bounded limiting parameter tuples that need
not satisfy the strict margins in a transfer domain.
-/

namespace Hilbert16.Interior

open Dulac Set Filter Function
open scoped Topology

noncomputable section

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

def lift (F : P × Plane → ℝ) (q : P × Plane) : Plane := (1,F q)

def Solves (F : P × Plane → ℝ) (p : P × ℝ) (z : ℝ → ℝ) : Prop :=
  z 0 = p.2 ∧ ∀ t ∈ Time, HasDerivAt z (F (p.1,t,z t)) t ∧ AnalyticAt ℝ F (p.1,t,z t)

def valid (F : P × Plane → ℝ) := {p | ∃ z, Solves F p z}

def solution (F : P × Plane → ℝ) (p : P × ℝ) :=
  Classical.epsilon (Solves F p)

def endpoint (F : P × Plane → ℝ) (p : P × ℝ) := solution F p 1

variable {F : P × Plane → ℝ} {p : P × ℝ} {z : ℝ → ℝ}

theorem solves (h : p ∈ valid F) : Solves F p (solution F p) :=
  Classical.epsilon_spec h

theorem Solves.lifted (h : Solves F p z) (t : ℝ) (ht : t ∈ Time) :
    GermFlow.Solution (lift F) p.1 (fun s => (s,z s)) t :=
  ⟨(hasDerivAt_id' t).prodMk (h.2 _ ht).1,analyticAt_const.prod (h.2 _ ht).2⟩

theorem Solves.unique {w : ℝ → ℝ} (hz : Solves F p z) (hw : Solves F p w) : EqOn z w Time := by
  have h := GermFlow.Solution.unique hz.lifted hw.lifted (Prod.ext rfl (hz.1.trans hw.1.symm))
  exact fun _ ht => congrArg Prod.snd (h ht)

theorem Solves.endpoint (hz : Solves F p z) : endpoint F p = z 1 :=
  (solves ⟨z,hz⟩).unique hz (right_mem_Icc.mpr zero_le_one)

theorem controlled {r : ℝ} (hr : 0 < r) (ha : ∀ x ∈ Strip r, AnalyticAt ℝ F (p.1,x))
    {A B : Cost} (hm : Majorizes (fun x => F (p.1,x)) r A B)
    (hs : (|p.2|+A.primitive 1)*Real.exp (B.primitive 1) < r) :
    p ∈ valid F ∧ ∀ t ∈ Time, |solution F p t| < r := by
  obtain ⟨z,h₀,hz⟩ := solution_of_integrated hr (fun x hx =>
    (ha x hx).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl) hm hs
  have h : Solves F p z := ⟨h₀,fun t ht =>
    ⟨(hz t ht).1,ha (t,z t) ⟨ht,abs_le.mp (hz t ht).2.le⟩⟩⟩
  have hv : p ∈ valid F := ⟨z,h⟩
  exact ⟨hv,fun t ht => by rw [(solves hv).unique h ht]; exact (hz _ ht).2⟩

variable [CompleteSpace P]

/-- One analytic trajectory family on the entire time interval,
jointly analytic also at both end times. -/
theorem local_family (h : p ∈ valid F) :
    ∃ f : (P × ℝ) × ℝ → ℝ, ∀ᶠ q in 𝓝 p, Solves F q (fun t => f (q,t)) ∧
      ∀ t ∈ Time, AnalyticAt ℝ f (q,t) := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨ψ,U,hU,δ,hδ,_,hr⟩ := GermFlow.analytic_along p.1 zero_le_one hz.lifted
  let k := fun q : P × ℝ => (q.1,((0:ℝ),q.2))
  have hk (q) : AnalyticAt ℝ k q := analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd)
  have hp : U ∈ 𝓝 (k p) := by simpa [k,hz.1] using hU
  let g := fun w : (P × ℝ) × ℝ => ψ (k w.1,w.2)
  let f := fun w => (g w).2
  refine ⟨f,?_⟩
  filter_upwards [(hk p).continuousAt hp] with q hq
  have h₀ : g (q,0) = (0,q.2) := (hr _ hq).1
  have hall (t) (ht : t ∈ Time) : AnalyticAt ℝ g (q,t) ∧
      GermFlow.Solution (lift F) q.1 (fun u => g (q,u)) t := by
    obtain ⟨ha,hd⟩ := (hr _ hq).2 t
      ⟨(neg_neg_of_pos hδ).trans_le ht.1,ht.2.trans_lt (lt_add_of_pos_right _ hδ)⟩
    exact ⟨ha.comp_of_eq (((hk _).comp analyticAt_fst).prod analyticAt_snd) rfl,hd⟩
  have he (t) (ht : t ∈ Time) : g (q,t) = (t,f (q,t)) := by
    let v := fun s => (g (q,s)).1 - s
    have hd (s) (hs : s ∈ Time) : HasDerivAt v 0 s := by
      refine (((hall s hs).2.1.hasFDerivAt.fst.hasDerivAt).sub (hasDerivAt_id' s)).congr_deriv ?_
      simp [lift]
    have hh := constant_of_derivWithin_zero (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc zero_lt_one t (Ico_subset_Icc_self ht))) t ht
    have hv : v 0 = 0 := by simp [v,h₀]
    exact Prod.ext (sub_eq_zero.mp (hh.trans hv)) rfl
  refine ⟨⟨congrArg Prod.snd h₀,fun t ht => ?_⟩,fun t ht => analyticAt_snd.comp (hall _ ht).1⟩
  have h' : HasDerivAt (fun s => g (q,s)) (lift F (q.1,g (q,t))) t ∧
      AnalyticAt ℝ (lift F) (q.1,g (q,t)) := (hall _ ht).2
  rw [he _ ht] at h'
  exact ⟨by simpa [lift] using h'.1.hasFDerivAt.snd.hasDerivAt,analyticAt_snd.comp h'.2⟩

theorem open_valid (F : P × Plane → ℝ) : IsOpen (valid F) := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨_,h⟩ := local_family hp
  exact h.mono fun _ h => ⟨_,h.1⟩

theorem analytic_endpoint (h : p ∈ valid F) : AnalyticAt ℝ (endpoint F) p := by
  obtain ⟨f,hf⟩ := local_family h
  have ha := hf.self_of_nhds.2 1 (right_mem_Icc.mpr zero_le_one)
  have he : AnalyticAt ℝ (fun q => f (q,1)) p := ha.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  exact he.congr (hf.mono fun _ h => h.1.endpoint.symm)

end
end Hilbert16.Interior

module

public import Hilbert16.Interior.Trace

@[expose] public section

/-!
# The graph and endpoint rule (§13.6–9)

All arguments of the ODE endpoint remain independent
variables in the equations. Along the physical graph,
a transverse variation of the output endpoint changes
the output state while leaving the ODE arguments fixed
to first order. This gives a nonzero reduced differential.
-/

namespace Hilbert16.Interior

open Dulac Filter Set Function Assembly
open scoped Topology

noncomputable section

variable (P Z Q : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- Read only the slots of the common auxiliary space needed in this rule. -/
structure Graph where
  field : Q × Plane → ℝ
  dom : Domain (Q × ℝ)
  solves : dom.U ⊆ valid field
  base : Domain (P × Ends)
  value : P × Ends → Z
  read : Z →L[ℝ] Q × ℝ
  out : P × Ends → ℝ
  analytic_value : AnalyticOnNhd ℝ value base.U
  analytic_out : AnalyticOnNhd ℝ out base.U

variable {P Z Q}

namespace Graph

variable (G : Graph P Z Q)

def known (p : P × Ends × Z) := (p.1,p.2.1)

theorem analytic_known (x : P × Ends × Z) : AnalyticAt ℝ known x :=
  analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)

def domain := both (G.base.pull known analytic_known)
  (G.dom.pull (fun x : P × Ends × Z => G.read x.2.2)
    (fun _ => (G.read.analyticAt _).comp (analyticAt_snd.comp analyticAt_snd)))

def equation (x : P × Ends × Z) :=
  (x.2.2-G.value (known x),endpoint G.field (G.read x.2.2)-G.out (known x))

def arg (p : P) (e : Ends) := G.read (G.value (p,e))

def output (p : P) (e : Ends) := G.out (p,e)

def residual (p : P) (e : Ends) := endpoint G.field (G.arg p e) - G.output p e

def admissible (p : P) (e : Ends) := (p,e) ∈ G.base.U ∧ G.arg p e ∈ G.dom.U

variable {p : P} {e : Ends}

theorem analytic_arg (h : G.admissible p e) : AnalyticAt ℝ (G.arg p) e :=
  (G.read.analyticAt _).comp ((G.analytic_value _ h.1).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl)

theorem analytic_output (h : G.admissible p e) : AnalyticAt ℝ (G.output p) e :=
  (G.analytic_out _ h.1).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl

theorem near_admissible (h : G.admissible p e) : ∀ᶠ b in 𝓝 e, G.admissible p b :=
  ((continuousAt_const.prodMk continuousAt_id).eventually (G.base.isOpen.mem_nhds h.1)).and
    ((G.analytic_arg h).continuousAt.eventually (G.dom.isOpen.mem_nhds h.2))

variable [CompleteSpace Q]

def rule : Rule P Z where
  dom := G.domain
  f := G.equation
  analytic x hx := by
    obtain ⟨h,h'⟩ := (mem_both _ _ _).mp hx
    have he : AnalyticAt ℝ (endpoint G.field) (G.read x.2.2) := analytic_endpoint (G.solves h')
    have hz : AnalyticAt ℝ (fun q : P × Ends × Z => q.2.2) x := analyticAt_snd.comp analyticAt_snd
    exact (hz.sub ((G.analytic_value _ h).comp (analytic_known x))).prod
      ((he.comp_of_eq ((G.read.analyticAt _).comp hz) rfl).sub ((G.analytic_out _ h).comp (analytic_known x)))

theorem regular (h : G.admissible p e) (v : Ends)
    (hz : fderiv ℝ (G.arg p) e v = 0) (ho : fderiv ℝ (G.output p) e v ≠ 0) :
    AnalyticAt ℝ (G.residual p) e ∧ fderiv ℝ (G.residual p) e ≠ 0 := by
  have ht := analytic_endpoint (G.solves h.2)
  have ha := G.analytic_arg h
  have hb := G.analytic_output h
  refine ⟨(ht.comp ha).sub hb,fun he => ho ?_⟩
  have hd := ((ht.differentiableAt.hasFDerivAt.comp _ ha.differentiableAt.hasFDerivAt).sub
    hb.differentiableAt.hasFDerivAt).fderiv
  change fderiv ℝ (G.residual p) e = _ at hd
  rw [he] at hd
  simpa [hz] using DFunLike.congr_fun hd.symm v

theorem physical_of_match {V : Plane → Plane} {U : Set Plane}
    (h : G.admissible p e) (v : Ends)
    (hv : fderiv ℝ (G.arg p) e v = 0) (ho : fderiv ℝ (G.output p) e v ≠ 0)
    (hu : IsOpen U) (hrun : Surface.Runs V U e.1 e.2)
    (hmatch : ∀ᶠ b in 𝓝 e, G.admissible p b → Surface.Runs V U b.1 b.2 → G.residual p b = 0) :
    Nonempty (Physical G.rule p V e (G.value (p,e))) := by
  let u := G.value (p,e)
  obtain ⟨ha,hd⟩ := G.regular h v hv ho
  refine ⟨⟨(mem_both _ _ _).mpr h,sub_self u,?_,U,hu,hrun,G.residual p,ha,hd,?_,?_⟩⟩
  · change Surjective (fderiv ℝ (fun a => a - u) u)
    have he : fderiv ℝ (fun a => a - u) u = ContinuousLinearMap.id ℝ _ :=
      ((hasFDerivAt_id (𝕜 := ℝ) u).sub_const u).fderiv
    rw [he]
    exact surjective_id
  · apply Eventually.of_forall
    intro y hy
    have he : y.2 = G.value (p,y.1) := sub_eq_zero.mp hy
    change endpoint G.field (G.read y.2) - G.out (p,y.1) = _
    rw [he]
    rfl
  filter_upwards [G.near_admissible h,hmatch] with b hb hc
  exact hc hb

theorem physical {V : Plane → Plane} {U : Set Plane}
    (h : G.admissible p e) (v : Ends)
    (hv : fderiv ℝ (G.arg p) e v = 0) (ho : fderiv ℝ (G.output p) e v ≠ 0)
    (hu : IsOpen U) (hrun : Surface.Runs V U e.1 e.2)
    (hchange : ∀ᶠ b in 𝓝 e, Surface.Runs V U b.1 b.2 →
      Nonempty (Change G.field (G.arg p b) V U b.1 b.2 (G.output p b))) :
    Nonempty (Physical G.rule p V e (G.value (p,e))) := by
  apply G.physical_of_match h v hv ho hu hrun
  filter_upwards [hchange] with b hc hb hR
  obtain ⟨D⟩ := hc hR
  exact sub_eq_zero.mpr (D.exact_match hu (G.solves hb.2) hR)

end Graph

end
end Hilbert16.Interior

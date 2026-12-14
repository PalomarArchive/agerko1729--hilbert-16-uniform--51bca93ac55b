module

public import Hilbert16.Interior.SceneMap

@[expose] public section

/-! # Analytic realizations of algebraic clock and state expressions -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Dulac Base
open Bridge (Formula Margins Code)

variable {α : Type} {U : Generic α} {E ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

namespace Realized

theorem pi [FiniteDimensional ℝ E] {f : Point α → ι → E} (h : ∀ i, Realized U (fun z => f z i)) : Realized U f := by
  classical
  let A (i) := Classical.choice (h i)
  let P := (i : ι) → (A i).param.X
  let v := fun (i : ι) (x : P × Plane) => (x.1 i,x.2)
  have hv (i x) : AnalyticAt ℝ (v i) x := by
    let L : P →L[ℝ] (A i).param.X := ContinuousLinearMap.proj i
    exact ((L.analyticAt _).comp analyticAt_fst).prod analyticAt_snd
  let D := Domain.all (fun i => (A i).dom.pull (v i) (hv i))
  have hk (i) (U : Set (P × Plane)) : Formula U (v i) :=
    (Code.first.apply (ContinuousLinearMap.proj i : P →L[ℝ] (A i).param.X)).pair Code.second
  have hm : Margins D := Margins.all (fun i => (A i).margins.pull (ha := hv i) (hk i _))
  have hc : Formula D.U (fun x i => (A i).read (v i x)) :=
    Code.pi (fun i => (A i).formula.comp (hk i _) (fun _ hx => mem_iInter.mp hx i))
  refine ⟨⟨pack P,fun p i => (A i).pick p,D,fun x i => (A i).read (v i x),?_,hm,hc,?_⟩⟩
  · intro x hx
    change P × Plane at x
    exact AnalyticAt.pi fun i => ((A i).analytic _ (mem_iInter.mp hx i)).comp (hv i x)
  filter_upwards [eventually_all.mpr (fun i => (A i).exactAt)] with z h
  exact ⟨mem_iInter.mpr (fun i => (h i).1),funext fun i => (h i).2⟩

theorem log {f : Point α → ℝ} (h : Realized U f) (hp : ∀ᶠ x in U.tested, 0 < f x) :
    Realized U (Real.log ∘ f) :=
  h.positive (b := id) .var .logarithm (fun _ => analyticAt_id) hp (fun _ h => analyticAt_log h)

theorem pow {f : Point α → ℝ} (h : Realized U f) (hp : ∀ᶠ x in U.tested, 0 < f x) (r : ℝ) :
    Realized U (fun x => f x^r) :=
  h.positive (b := id) (v := fun z => z^r) .var (.power r) (fun _ => analyticAt_id) hp (fun _ h => Euler.analytic_power r h)

theorem cmul {f g : Point α → ℂ} (h : Realized U f) (k : Realized U g) : Realized U (f*g) :=
  (h.pair k).map (v := fun z : ℂ × ℂ => z.1*z.2) (Code.first.cmul Code.second) fun _ => analyticAt_fst.mul analyticAt_snd

end Realized

namespace Clock
variable (C : Clock U)

theorem represent : Realized U (C.τ ∘ project) := by
  let v := fun w : ℝ × Plane => sign C.direction*(w.2.1-w.1)
  have hv (x) : AnalyticAt ℝ v x :=
    analyticAt_const.mul ((analyticAt_fst.comp analyticAt_snd).sub analyticAt_fst)
  have hc : Formula univ v := (Code.const _).mul (Code.second.fst.sub .first)
  refine (((Realized.parameter U C.center).pair (Realized.plane U )).map hc hv).congr (.of_forall fun _ => ?_)
  exact (side_mul ..).symm

theorem represent_term (t : Term α) : Realized U (C.value t ∘ project) :=
  (Realized.parameter U (fun a => t.coefficient a (C.center a))).cmul
    ((C.represent.pow (U.from_base.eventually C.positive) t.weight).map (.linear Complex.ofRealCLM) (Complex.ofRealCLM.analyticAt))

end Clock

theorem Controlled.represent {f : ScalarAt α} (h : Controlled U f) : Realized U (f ∘ project) := by
  obtain ⟨C,_,⟨S⟩⟩ := Scheme.raw (fun _ : Unit => h) (fun _ => 0)
  have hr : Realized U (S.args ∘ project) := Realized.pi fun i => C.represent_term (S.input i)
  have hv := hr.compact S.lim (analyticAt_pi_iff.mp S.analytic ())
  refine ((C.represent_term (S.output ())).cmul hv).congr ?_
  exact (U.from_base.eventually S.formula).mono fun _ h => (h ()).symm

theorem RealExpr.represent {f : RealAt α} (h : RealExpr U f) : Realized U (f ∘ project) :=
  h.expr.control.represent.map (.linear Complex.reCLM) (Complex.reCLM.analyticAt)

theorem Coordinate.represent (D : Coordinate U) : Realized U D.sample := by
  let f := fun w : (ℝ × ℝ) × Plane => w.1.1*w.2.2 + w.1.2
  have hf (x) : AnalyticAt ℝ f x :=
    ((analyticAt_fst.comp analyticAt_fst).mul (analyticAt_snd.comp analyticAt_snd)).add
      (analyticAt_snd.comp analyticAt_fst)
  have hc : Formula univ f := (Code.first.fst.mul Code.second.snd).add Code.first.snd
  exact ((D.hs.represent.pair D.ho.represent).pair (Realized.plane U)).map hc hf

end Hilbert16.Interior.Scene

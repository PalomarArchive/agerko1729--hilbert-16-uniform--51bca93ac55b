module

public import Hilbert16.Flags.Intrinsic.SourceCover

@[expose] public section

/-! The arithmetic of displaced jets at an affine background
carries every directional derivative. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α : Type} {B : Box} {D : System α} (G : StateGraph D B)
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ}

variable {G} {f : B.X × B.Y → ℂ}
lemma InitialValue.sum {I : Type*} (s : Finset I) {F : I → B.X × B.Y → ℂ}
    (h : ∀ i ∈ s, G.InitialValue bg (F i)) : G.InitialValue bg (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact InitialValue.constant 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun _ hx => h _ (Finset.mem_insert_of_mem hx))

variable (h : G.Linked bg)
include h

variable {F : Point D.n (ComplexSpace B.Y) → ℂ} {g : ComplexSpace B.Y → ℂ}
theorem Linked.initial_diff_input (hf : D.M.JetDisplaced bg (incline B.Y B.b) F g) (v : B.X × B.Y) :
    G.InitialValue bg (slope (F ∘ G.pointAt (incline B.Y) Prod.snd) v) := by
  have ha := (standard_linked h.analytic h.agrees).velocity.analytic
  let t := G.pointAt (incline B.Y) Prod.snd
  let b := Module.finBasis ℂ (Point D.n (ComplexSpace B.Y))
  let Q (i) := fun x => b.repr (fderiv ℝ t x v) i * lineDeriv ℂ F (t x) (b i)
  have hQ (i) : G.InitialValue bg (Q i) :=
    ((h.source_velocity v (b.coord i).toContinuousLinearMap).covered h (Chart.Cover.refl _)).mul (.input (hf.line (b i)))
  refine (InitialValue.sum Finset.univ (fun i _ => hQ i)).congr ?_
  filter_upwards [ha,h.probe.interior.eventually (hf.displaced).analytic] with x hx hu
  have hd := ((hu.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp x hx.differentiableAt.hasFDerivAt).fderiv
  simp only [slope,hd,Finset.sum_apply,Q,t,hu.differentiableAt.lineDeriv_eq_fderiv]
  change (∑ i, b.repr (fderiv ℝ t x v) i • fderiv ℂ F (t x) (b i)) = fderiv ℂ F (t x) (fderiv ℝ t x v)
  simp only [← map_smul,← map_sum,b.sum_repr]

theorem Linked.initial_hol (hf : G.InitialValue bg f) : ∀ᶠ x in B.nearby, AnalyticAt ℝ f x := by
  induction hf with
  | input hf =>
    filter_upwards [(standard_linked h.analytic h.agrees).velocity.analytic,
      h.probe.interior.eventually hf.displaced.analytic] with x hx hu
    exact hu.restrictScalars.comp hx
  | constant _ => exact .of_forall fun _ => analyticAt_const
  | ordinary h' => exact ((h'.derivatives h.differential).analytic).mono fun _ ha => (Complex.ofRealCLM.analyticAt _).comp ha
  | add _ _ ih ik => exact (ih.and ik).mono fun _ hx => hx.1.add hx.2
  | mul _ _ ih ik => exact (ih.and ik).mono fun _ hx => hx.1.mul hx.2
  | congr _ he ih =>
    apply eventually_bind.mpr
    filter_upwards [ih.filter_mono B.ranges_le_nearby,eventually_bind.mp he] with x hx he
    exact (hx.congr he).eventually_analyticAt

theorem Linked.initial_slope_mem (hf : G.InitialValue bg f) (v : B.X × B.Y) :
    G.InitialValue bg (slope f v) := by
  induction hf with
  | input hf => exact h.initial_diff_input hf v
  | constant _ => exact (InitialValue.constant 0).congr (.of_forall fun _ => by simp [slope])
  | ordinary h' =>
    refine (InitialValue.ordinary ((h'.derivatives h.differential).regular v)).congr ?_
    filter_upwards [(h'.derivatives h.differential).analytic] with x hx
    exact (DFunLike.congr_fun (Complex.ofRealCLM.hasFDerivAt.comp x hx.differentiableAt.hasFDerivAt).fderiv v).symm
  | add hf hg ih ik =>
    refine (ih.add ik).congr ?_
    filter_upwards [h.initial_hol hf,h.initial_hol hg] with x hx hy
    simp only [Pi.add_apply,slope,fderiv_add hx.differentiableAt hy.differentiableAt,add_apply]
  | mul hf hg ih ik =>
    refine ((hf.mul ik).add (hg.mul ih)).congr ?_
    filter_upwards [h.initial_hol hf,h.initial_hol hg] with x hx hy
    simp only [Pi.add_apply,Pi.mul_apply,slope,fderiv_mul hx.differentiableAt hy.differentiableAt,add_apply,smul_apply,smul_eq_mul]
  | congr _ he ih =>
    refine ih.congr (eventually_bind.mpr ?_)
    filter_upwards [eventually_bind.mp he] with x hx
    exact (Filter.EventuallyEq.fderiv (𝕜 := ℝ) hx).mono fun _ ht => congrArg (fun d => d v) ht

theorem Linked.initial_full {R : B.GermRing} (hr : ∀ {f},G.InitialValue bg (Complex.ofReal ∘ f) → f ∈ R.ring)
    {f : B.Scalar} (hf : G.InitialValue bg (Complex.ofReal ∘ f)) : f ∈ R.full := by
  let P := fun f : B.Scalar => G.InitialValue bg (Complex.ofReal ∘ f)
  have ha (f : B.Scalar) (hf : P f) : ∀ᶠ x in B.nearby,AnalyticAt ℝ f x :=
    (h.initial_hol hf).mono fun _ hx => (Complex.reCLM.analyticAt _).comp hx
  refine Box.GermRing.closed (P:=P) (fun _ hf => hr hf) ha ?_ hf
  intro f hf v
  refine (h.initial_slope_mem hf v).congr ?_
  filter_upwards [ha f hf] with x hx
  exact DFunLike.congr_fun (Complex.ofRealCLM.hasFDerivAt.comp x hx.differentiableAt.hasFDerivAt).fderiv v

end Hilbert16.Insertion.StateGraph

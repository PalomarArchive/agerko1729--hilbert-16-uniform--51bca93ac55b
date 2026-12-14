module

public import Hilbert16.Flags.Extensible

@[expose] public section

/-! Arithmetic in the independently displaced transfers with regular
flag coefficients. Every directional derivative uses the same inputs. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α : Type} {B : Box} {D : System α} (G : StateGraph D B)
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ}

inductive Source : (B.X × B.Y → ℂ) → Prop
  | input {F g} (h : D.M.UniformAction (incline B.Y B.b) F g) : Source (F ∘ G.pointAt (incline B.Y) Prod.snd)
  | constant (c : ℂ) : Source (fun _ => c)
  | real {f} (h : G.W.Regular f) : Source (Complex.ofReal ∘ f)
  | add {f g} (h : Source f) (k : Source g) : Source (f+g)
  | mul {f g} (h : Source f) (k : Source g) : Source (f*g)
  | congr {f g} (h : Source f) (he : f =ᶠ[B.nearby] g) : Source g


variable {G} {f : B.X × B.Y → ℂ}
lemma Source.sum {I : Type*} (s : Finset I) {F : I → B.X × B.Y → ℂ}
    (h : ∀ i ∈ s, G.Source (F i)) : G.Source (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Source.constant 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun _ hx => h _ (Finset.mem_insert_of_mem hx))

variable (h : G.Linked bg)
include h

lemma Linked.source_velocity (v : B.X × B.Y) (p : Point D.n (ComplexSpace B.Y) →L[ℂ] ℂ) :
    G.Source (fun x => p (fderiv ℝ (G.pointAt (incline B.Y) Prod.snd) x v)) := by
  let Y := ComplexSpace B.Y
  let ξ := (incline B.Y : B.Y → Y)
  let τ := (Prod.snd : B.X × B.Y → B.Y)
  have hz := eventually_all.mpr fun i => (h.differential i).analytic
  have ha : ∀ᶠ x in B.nearby, AnalyticAt ℝ (ξ ∘ τ) x :=
    .of_forall fun _ => ((incline B.Y).analyticAt _).comp analyticAt_snd
  have hd (i) := (h.differential i).regular v
  have hm (P : Y →L[ℂ] ℂ) : G.Source (fun x => P (fderiv ℝ (ξ ∘ τ) x v)) := by
    let L := (incline B.Y).comp (ContinuousLinearMap.snd ℝ B.X B.Y)
    change G.Source (fun x => P (fderiv ℝ L x v))
    simp only [ContinuousLinearMap.fderiv]
    exact Source.constant _
  let u := fun j : Fin (D.n+1) => ((Pi.single j (1:ℂ),0) : Point D.n Y)
  let f := fun j x => (Scales.diff (G.W.Z j.rev) v x : ℂ) * p (u j)
  have hf (j : Fin (D.n+1)) : G.Source (f j) :=
    Source.mul (.real (hd j.rev)) (Source.constant _)
  let P := p.comp (ContinuousLinearMap.inr ℂ _ _)
  refine ((Source.sum Finset.univ fun i _ => hf i).add (hm P)).congr ?_
  filter_upwards [hz,ha] with x hz ha
  have hx := (hasFDerivAt_pi.mpr (fun j : Fin (D.n+1) =>
    Complex.ofRealCLM.hasFDerivAt.comp x (hz j.rev).differentiableAt.hasFDerivAt)).prodMk ha.differentiableAt.hasFDerivAt
  have he : fderiv ℝ (G.pointAt ξ τ) x v =
      (fun j => (Scales.diff (G.W.Z j.rev) v x:ℂ),fderiv ℝ (ξ ∘ τ) x v) :=
    congrArg (fun d : B.X × B.Y →L[ℝ] Point D.n Y => d v) hx.fderiv
  let t := fun j : Fin (D.n+1) => (Scales.diff (G.W.Z j.rev) v x:ℂ)
  have hu : (∑ j, t j • u j) = (t,0) := by
    ext j <;> simp [u,Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,Pi.single_apply,mul_ite]
  change _ = p (fderiv ℝ (G.pointAt ξ τ) x v)
  rw [he,show (t,fderiv ℝ (ξ ∘ τ) x v) = (∑ j, t j • u j) + (0,fderiv ℝ (ξ ∘ τ) x v) by rw [hu]; simp,
    map_add,map_sum]
  simp only [map_smul,Pi.add_apply,Finset.sum_apply]
  rfl

variable {F : Point D.n (ComplexSpace B.Y) → ℂ} {g : ComplexSpace B.Y → ℂ}
theorem Linked.source_diff_input (hf : D.M.UniformAction (incline B.Y B.b) F g) (v : B.X × B.Y) :
    G.Source (slope (F ∘ G.pointAt (incline B.Y) Prod.snd) v) := by
  have ha := (standard_linked h.analytic h.agrees).velocity.analytic
  let t := G.pointAt (incline B.Y) Prod.snd
  let b := Module.finBasis ℂ (Point D.n (ComplexSpace B.Y))
  let Q (i) := fun x => b.repr (fderiv ℝ t x v) i * lineDeriv ℂ F (t x) (b i)
  have hQ (i) : G.Source (Q i) :=
    (h.source_velocity v (b.coord i).toContinuousLinearMap).mul (.input (hf.line (b i)))
  refine (Source.sum Finset.univ (fun i _ => hQ i)).congr ?_
  filter_upwards [ha,h.probe.interior.eventually (hf.displaced h.analytic).analytic] with x hx hu
  have hd := ((hu.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp x hx.differentiableAt.hasFDerivAt).fderiv
  simp only [slope,hd,Finset.sum_apply,Q,t,hu.differentiableAt.lineDeriv_eq_fderiv]
  change (∑ i, b.repr (fderiv ℝ t x v) i • fderiv ℂ F (t x) (b i)) = fderiv ℂ F (t x) (fderiv ℝ t x v)
  simp only [← map_smul,← map_sum,b.sum_repr]

theorem Linked.source_hol (hf : G.Source f) : ∀ᶠ x in B.nearby, AnalyticAt ℝ f x := by
  induction hf with
  | input hf => exact h.extensible_analytic_input hf
  | constant _ => exact .of_forall fun _ => analyticAt_const
  | real h' => exact ((h'.derivatives h.differential).analytic).mono fun _ ha => (Complex.ofRealCLM.analyticAt _).comp ha
  | add _ _ ih ik => exact (ih.and ik).mono fun _ hx => hx.1.add hx.2
  | mul _ _ ih ik => exact (ih.and ik).mono fun _ hx => hx.1.mul hx.2
  | congr _ he ih =>
    apply eventually_bind.mpr
    filter_upwards [ih.filter_mono B.ranges_le_nearby,eventually_bind.mp he] with x hx he
    exact (hx.congr he).eventually_analyticAt

theorem Linked.source_slope_mem (hf : G.Source f) (v : B.X × B.Y) :
    G.Source (slope f v) := by
  induction hf with
  | input hf => exact h.source_diff_input hf v
  | constant _ => exact (Source.constant 0).congr (.of_forall fun _ => by simp [slope])
  | real h' =>
    refine (Source.real ((h'.derivatives h.differential).regular v)).congr ?_
    filter_upwards [(h'.derivatives h.differential).analytic] with x hx
    exact (DFunLike.congr_fun (Complex.ofRealCLM.hasFDerivAt.comp x hx.differentiableAt.hasFDerivAt).fderiv v).symm
  | add hf hg ih ik =>
    refine (ih.add ik).congr ?_
    filter_upwards [h.source_hol hf,h.source_hol hg] with x hx hy
    simp only [Pi.add_apply,slope,fderiv_add hx.differentiableAt hy.differentiableAt,add_apply]
  | mul hf hg ih ik =>
    refine ((hf.mul ik).add (hg.mul ih)).congr ?_
    filter_upwards [h.source_hol hf,h.source_hol hg] with x hx hy
    simp only [Pi.add_apply,Pi.mul_apply,slope,fderiv_mul hx.differentiableAt hy.differentiableAt,add_apply,smul_apply,smul_eq_mul]
  | congr _ he ih =>
    refine ih.congr (eventually_bind.mpr ?_)
    filter_upwards [eventually_bind.mp he] with x hx
    exact (Filter.EventuallyEq.fderiv (𝕜 := ℝ) hx).mono fun _ ht => congrArg (fun d => d v) ht

omit h
variable (G)

def sourceRing : Subring B.Scalar where
  carrier := {f | G.Source (Complex.ofReal ∘ f)}
  zero_mem' := .constant 0
  one_mem' := .constant 1
  add_mem' hf hg := Source.congr (hf.add hg) (.of_forall fun x => (Complex.ofReal_add _ _).symm)
  mul_mem' hf hg := Source.congr (hf.mul hg) (.of_forall fun x => (Complex.ofReal_mul _ _).symm)
  neg_mem' hf := Source.congr ((Source.constant (-1)).mul hf)
    (.of_forall fun x => by simp only [Pi.mul_apply,comp_apply,Pi.neg_apply,Complex.ofReal_neg,neg_one_mul])

variable {G}
include h

lemma Linked.source_smooth {f : B.Scalar} (hf : f ∈ G.sourceRing) : ∀ᶠ x in B.nearby,AnalyticAt ℝ f x :=
  (h.source_hol hf).mono fun _ hx => (Complex.reCLM.analyticAt _).comp hx

lemma Linked.source_derivative {f : B.Scalar} (hf : f ∈ G.sourceRing) (v) : Scales.diff f v ∈ G.sourceRing := by
  refine (h.source_slope_mem hf v).congr ?_
  filter_upwards [h.source_smooth hf] with x hx
  exact DFunLike.congr_fun (Complex.ofRealCLM.hasFDerivAt.comp x hx.differentiableAt.hasFDerivAt).fderiv v

lemma Linked.source_full {R : B.GermRing} (hr : G.sourceRing ≤ R.ring) : G.sourceRing ≤ R.full :=
  fun _ hf => Box.GermRing.closed (P:=fun f => f ∈ G.sourceRing) (fun _ ha => hr ha)
    (fun _ ha => h.source_smooth ha) (fun _ ha => h.source_derivative ha) hf

end Hilbert16.Insertion.StateGraph

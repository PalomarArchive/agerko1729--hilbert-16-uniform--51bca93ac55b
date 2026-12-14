module

public import Hilbert16.Flags.UniformAction
public import Hilbert16.Flags.CoverInsertion

@[expose] public section

/-! Independently displaced input expansions provide the full
directional derivatives required by the signed algebra. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α : Type} {B : Box} {D : System α} (G : StateGraph D B)
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ}

inductive Extensible : (B.X × B.Y → ℂ) → Prop
  | input {F g} (h : D.M.UniformAction (incline B.Y B.b) F g) : Extensible (F ∘ G.pointAt (incline B.Y) Prod.snd)
  | constant (c : ℂ) : Extensible (fun _ => c)
  | real {f} (h : f ∈ G.chart.universal.full) : Extensible (Complex.ofReal ∘ f)
  | add {f g} (h : Extensible f) (k : Extensible g) : Extensible (f+g)
  | mul {f g} (h : Extensible f) (k : Extensible g) : Extensible (f*g)
  | congr {f g} (h : Extensible f) (he : f =ᶠ[B.nearby] g) : Extensible g


variable {G} {f : B.X × B.Y → ℂ}
lemma Extensible.sum {I : Type*} (s : Finset I) {F : I → B.X × B.Y → ℂ}
    (h : ∀ i ∈ s, G.Extensible (F i)) : G.Extensible (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Extensible.constant 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun _ hx => h _ (Finset.mem_insert_of_mem hx))

variable (h : G.Linked bg)
include h

omit h in
lemma Extensible.covered {β : Type} {E : System β} {J : Box} {H : StateGraph E J} {bh}
    (hf : G.Extensible f) (hh : H.Linked bh) {p} (P : G.chart.Cover H.chart p) :
    ∃ U, E.M.LocalSigned bh (incline J.Y J.b) U ∧
      U.root ∘ H.pointAt (incline J.Y) Prod.snd =ᶠ[J.nearby] f ∘ p := by
  induction hf with
  | @input F g h' =>
    obtain ⟨U,hU,he,_⟩ := (h'.mapped (rateMap P) (rateMap_faithful P) hh.analytic P.analytic P.base).germ
    exact ⟨U,hU.signed,(he.comp_tendsto hh.probe.interior).trans ((rateMap_matches P).fun_comp F)⟩
  | constant c => exact hh.native_rep (Native.const _ _ c)
  | real h' =>
    obtain ⟨U,K,hj,hU,he⟩ := (Box.GermRing.mem h') hh P
    exact ⟨U,⟨K,hj,hU⟩,he⟩
  | add _ _ ih ik =>
    obtain ⟨U,⟨J,hj,hu⟩,he⟩ := ih
    obtain ⟨V,⟨K,hk,hv⟩,hf⟩ := ik
    refine ⟨U.plus V,⟨_,inter_mem hj hk,(hu.restrict inter_subset_left).plus (hv.restrict inter_subset_right)⟩,?_⟩
    rw [Tree.plus_root]
    exact he.add hf
  | mul _ _ ih ik =>
    obtain ⟨U,⟨J,hj,hu⟩,he⟩ := ih
    obtain ⟨V,⟨K,hk,hv⟩,hf⟩ := ik
    refine ⟨U.product V,⟨_,inter_mem hj hk,(hu.restrict inter_subset_left).product (hv.restrict inter_subset_right)⟩,?_⟩
    rw [Tree.product_root]
    exact he.mul hf
  | congr _ he ih =>
    obtain ⟨U,hU,hf⟩ := ih
    exact ⟨U,hU,hf.trans (he.comp_tendsto P.ambient)⟩

lemma Linked.extensible_velocity (v : B.X × B.Y) (p : Point D.n (ComplexSpace B.Y) →L[ℂ] ℂ) :
    G.Extensible (fun x => p (fderiv ℝ (G.pointAt (incline B.Y) Prod.snd) x v)) := by
  let Y := ComplexSpace B.Y
  let ξ := (incline B.Y : B.Y → Y)
  let τ := (Prod.snd : B.X × B.Y → B.Y)
  have hz := eventually_all.mpr fun i => (h.differential i).analytic
  have ha : ∀ᶠ x in B.nearby, AnalyticAt ℝ (ξ ∘ τ) x :=
    .of_forall fun _ => ((incline B.Y).analyticAt _).comp analyticAt_snd
  have hd (i) := Chart.universal_regular (C := G.chart) h.differential ((h.differential i).regular v)
  have hm (P : Y →L[ℂ] ℂ) : G.Extensible (fun x => P (fderiv ℝ (ξ ∘ τ) x v)) := by
    let L := (incline B.Y).comp (ContinuousLinearMap.snd ℝ B.X B.Y)
    change G.Extensible (fun x => P (fderiv ℝ L x v))
    simp only [ContinuousLinearMap.fderiv]
    exact Extensible.constant _
  let u := fun j : Fin (D.n+1) => ((Pi.single j (1:ℂ),0) : Point D.n Y)
  let f := fun j x => (Scales.diff (G.W.Z j.rev) v x : ℂ) * p (u j)
  have hf (j : Fin (D.n+1)) : G.Extensible (f j) :=
    Extensible.mul (.real (hd j.rev)) (Extensible.constant _)
  let P := p.comp (ContinuousLinearMap.inr ℂ _ _)
  refine ((Extensible.sum Finset.univ fun i _ => hf i).add (hm P)).congr ?_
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
theorem Linked.extensible_analytic_input (hf : D.M.UniformAction (incline B.Y B.b) F g) :
    ∀ᶠ x in B.nearby, AnalyticAt ℝ (F ∘ G.pointAt (incline B.Y) Prod.snd) x := by
  have ha := (standard_linked h.analytic h.agrees).velocity.analytic
  filter_upwards [ha,h.probe.interior.eventually (hf.displaced h.analytic).analytic] with x hx hu
  exact hu.restrictScalars.comp hx

theorem Linked.extensible_diff_input (hf : D.M.UniformAction (incline B.Y B.b) F g) (v : B.X × B.Y) :
    G.Extensible (slope (F ∘ G.pointAt (incline B.Y) Prod.snd) v) := by
  have ha := (standard_linked h.analytic h.agrees).velocity.analytic
  let t := G.pointAt (incline B.Y) Prod.snd
  let b := Module.finBasis ℂ (Point D.n (ComplexSpace B.Y))
  let Q (i) := fun x => b.repr (fderiv ℝ t x v) i * lineDeriv ℂ F (t x) (b i)
  have hQ (i) : G.Extensible (Q i) :=
    (h.extensible_velocity v (b.coord i).toContinuousLinearMap).mul (.input (hf.line (b i)))
  refine (Extensible.sum Finset.univ (fun i _ => hQ i)).congr ?_
  filter_upwards [ha,h.probe.interior.eventually (hf.displaced h.analytic).analytic] with x hx hu
  have hd := ((hu.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp x hx.differentiableAt.hasFDerivAt).fderiv
  simp only [slope,hd,Finset.sum_apply,Q,t,hu.differentiableAt.lineDeriv_eq_fderiv]
  change (∑ i, b.repr (fderiv ℝ t x v) i • fderiv ℂ F (t x) (b i)) = fderiv ℂ F (t x) (fderiv ℝ t x v)
  simp only [← map_smul,← map_sum,b.sum_repr]

theorem Linked.extensible_hol (hf : G.Extensible f) : ∀ᶠ x in B.nearby, AnalyticAt ℝ f x := by
  induction hf with
  | input hf => exact h.extensible_analytic_input hf
  | constant _ => exact .of_forall fun _ => analyticAt_const
  | real h' => exact (Box.GermRing.analytic h').mono fun _ ha => (Complex.ofRealCLM.analyticAt _).comp ha
  | add _ _ ih ik => exact (ih.and ik).mono fun _ hx => hx.1.add hx.2
  | mul _ _ ih ik => exact (ih.and ik).mono fun _ hx => hx.1.mul hx.2
  | congr _ he ih =>
    apply eventually_bind.mpr
    filter_upwards [ih.filter_mono B.ranges_le_nearby,eventually_bind.mp he] with x hx he
    exact (hx.congr he).eventually_analyticAt

theorem Linked.extensible_slope_mem (hf : G.Extensible f) (v : B.X × B.Y) :
    G.Extensible (slope f v) := by
  induction hf with
  | input hf => exact h.extensible_diff_input hf v
  | constant _ => exact (Extensible.constant 0).congr (.of_forall fun _ => by simp [slope])
  | real h' =>
    refine (Extensible.real (Box.GermRing.partials h' v)).congr ?_
    filter_upwards [Box.GermRing.analytic h'] with x hx
    exact (DFunLike.congr_fun (Complex.ofRealCLM.hasFDerivAt.comp x hx.differentiableAt.hasFDerivAt).fderiv v).symm
  | add hf hg ih ik =>
    refine (ih.add ik).congr ?_
    filter_upwards [h.extensible_hol hf,h.extensible_hol hg] with x hx hy
    simp only [Pi.add_apply,slope,fderiv_add hx.differentiableAt hy.differentiableAt,add_apply]
  | mul hf hg ih ik =>
    refine ((hf.mul ik).add (hg.mul ih)).congr ?_
    filter_upwards [h.extensible_hol hf,h.extensible_hol hg] with x hx hy
    simp only [Pi.add_apply,Pi.mul_apply,slope,fderiv_mul hx.differentiableAt hy.differentiableAt,add_apply,smul_apply,smul_eq_mul]
  | congr _ he ih =>
    refine ih.congr (eventually_bind.mpr ?_)
    filter_upwards [eventually_bind.mp he] with x hx
    exact (Filter.EventuallyEq.fderiv (𝕜 := ℝ) hx).mono fun _ ht => congrArg (fun d => d v) ht

theorem Linked.extensible_full {f : B.Scalar} (hf : G.Extensible (Complex.ofReal ∘ f)) : f ∈ G.chart.universal.full := by
  let P := fun f : B.Scalar => G.Extensible (Complex.ofReal ∘ f)
  have ha (f : B.Scalar) (hf : P f) : ∀ᶠ x in B.nearby, AnalyticAt ℝ f x :=
    (h.extensible_hol hf).mono fun _ hx => (Complex.reCLM.analyticAt _).comp hx
  refine Box.GermRing.closed (P := P) ?_ ha ?_ hf
  · intro f hf β E B H c hg a R
    obtain ⟨U,⟨J,hj,hu⟩,he⟩ := Extensible.covered hf hg R
    exact ⟨U,J,hj,hu,he⟩
  intro f hf v
  refine (h.extensible_slope_mem hf v).congr ?_
  filter_upwards [ha f hf] with x hx
  exact DFunLike.congr_fun (Complex.ofRealCLM.hasFDerivAt.comp x hx.differentiableAt.hasFDerivAt).fderiv v

theorem Linked.universal_model {f : B.Scalar} {J : Set (ComplexSpace B.Y)} (P : D.M.Model bg J)
    (hj : J ∈ 𝓝 (incline B.Y B.b))
    (he : P.value ∘ G.pointAt (incline B.Y) Prod.snd =ᶠ[B.nearby] Complex.ofReal ∘ f) :
    f ∈ G.chart.universal.full :=
  h.extensible_full ((Extensible.input (P.uniformAction hj)).congr he)

end Hilbert16.Insertion.StateGraph




module

public import Hilbert16.Flags.Displaced
public import Hilbert16.Flags.ProjectedLower

@[expose] public section

/-! Independently displaced input expansions provide the full
directional derivatives required by the signed algebra. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α : Type} {B : Box} {D : System α} (G : StateGraph D B)
  (bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ)

inductive Native : (B.X × B.Y → ℂ) → Prop
  | input {F g} (h : D.M.Displaced bg (incline B.Y B.b) F g) : Native (F ∘ G.pointAt (incline B.Y) Prod.snd)
  | real {f} (h : f ∈ (G.presented bg).full) : Native (Complex.ofReal ∘ f)
  | add {f g} (h : Native f) (k : Native g) : Native (f+g)
  | mul {f g} (h : Native f) (k : Native g) : Native (f*g)
  | congr {f g} (h : Native f) (he : f =ᶠ[B.nearby] g) : Native g

lemma Native.const (c : ℂ) : G.Native bg (fun _ => c) :=
  .input (Displaced.ordinary (g := fun _ => c) analyticAt_const)

variable {G bg} {f : B.X × B.Y → ℂ}
lemma Native.sum {I : Type*} (s : Finset I) {F : I → B.X × B.Y → ℂ}
    (h : ∀ i ∈ s, G.Native bg (F i)) : G.Native bg (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Native.const _ _ 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun _ hx => h _ (Finset.mem_insert_of_mem hx))

variable (h : G.Linked bg)
include h

lemma Linked.native_rep (hf : G.Native bg f) :
    ∃ U, D.M.LocalSigned bg (incline B.Y B.b) U ∧ U.root ∘ G.pointAt (incline B.Y) Prod.snd =ᶠ[B.nearby] f := by
  induction hf with
  | input h' =>
    obtain ⟨U,hU,he,_⟩ := h'.germ
    exact ⟨U,hU.signed,he.comp_tendsto h.probe.interior⟩
  | real h' =>
    obtain ⟨U,J,hj,hU,he⟩ := Box.GermRing.mem h'
    exact ⟨U,⟨J,hj,hU⟩,he⟩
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
    exact ⟨U,hU,hf.trans he⟩

lemma Linked.native_velocity (v : B.X × B.Y) (p : Point D.n (ComplexSpace B.Y) →L[ℂ] ℂ) :
    G.Native bg (fun x => p (fderiv ℝ (G.pointAt (incline B.Y) Prod.snd) x v)) := by
  let Y := ComplexSpace B.Y
  let ξ := (incline B.Y : B.Y → Y)
  let τ := (Prod.snd : B.X × B.Y → B.Y)
  have hz := eventually_all.mpr fun i => (h.differential i).analytic
  have ha : ∀ᶠ x in B.nearby, AnalyticAt ℝ (ξ ∘ τ) x :=
    .of_forall fun _ => ((incline B.Y).analyticAt _).comp analyticAt_snd
  have hd (i) := h.probe.regular_full h.differential ((h.differential i).regular v)
  have hm (P : Y →L[ℂ] ℂ) : G.Native bg (fun x => P (fderiv ℝ (ξ ∘ τ) x v)) := by
    let L := (incline B.Y).comp (ContinuousLinearMap.snd ℝ B.X B.Y)
    change G.Native bg (fun x => P (fderiv ℝ L x v))
    simp only [ContinuousLinearMap.fderiv]
    exact Native.const _ _ _
  let u := fun j : Fin (D.n+1) => ((Pi.single j (1:ℂ),0) : Point D.n Y)
  let f := fun j x => (Scales.diff (G.W.Z j.rev) v x : ℂ) * p (u j)
  have hf (j : Fin (D.n+1)) : G.Native bg (f j) :=
    Native.mul (.real (hd j.rev)) (Native.const _ _ _)
  let P := p.comp (ContinuousLinearMap.inr ℂ _ _)
  refine ((Native.sum Finset.univ fun i _ => hf i).add (hm P)).congr ?_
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
theorem Linked.native_analytic_input (hf : D.M.Displaced bg (incline B.Y B.b) F g) :
    ∀ᶠ x in B.nearby, AnalyticAt ℝ (F ∘ G.pointAt (incline B.Y) Prod.snd) x := by
  have ha := (standard_linked h.analytic h.agrees).velocity.analytic
  filter_upwards [ha,h.probe.interior.eventually hf.analytic] with x hx hu
  exact hu.restrictScalars.comp hx

theorem Linked.native_diff_input (hf : D.M.Displaced bg (incline B.Y B.b) F g) (v : B.X × B.Y) :
    G.Native bg (slope (F ∘ G.pointAt (incline B.Y) Prod.snd) v) := by
  have ha := (standard_linked h.analytic h.agrees).velocity.analytic
  let t := G.pointAt (incline B.Y) Prod.snd
  let b := Module.finBasis ℂ (Point D.n (ComplexSpace B.Y))
  let Q (i) := fun x => b.repr (fderiv ℝ t x v) i * lineDeriv ℂ F (t x) (b i)
  have hQ (i) : G.Native bg (Q i) :=
    (h.native_velocity v (b.coord i).toContinuousLinearMap).mul (.input (hf.line (b i)))
  refine (Native.sum Finset.univ (fun i _ => hQ i)).congr ?_
  filter_upwards [ha,h.probe.interior.eventually hf.analytic] with x hx hu
  have hd := ((hu.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp x hx.differentiableAt.hasFDerivAt).fderiv
  simp only [slope,hd,Finset.sum_apply,Q,t,hu.differentiableAt.lineDeriv_eq_fderiv]
  change (∑ i, b.repr (fderiv ℝ t x v) i • fderiv ℂ F (t x) (b i)) = fderiv ℂ F (t x) (fderiv ℝ t x v)
  simp only [← map_smul,← map_sum,b.sum_repr]

theorem Linked.native_hol (hf : G.Native bg f) : ∀ᶠ x in B.nearby, AnalyticAt ℝ f x := by
  induction hf with
  | input hf => exact h.native_analytic_input hf
  | real h' => exact (Box.GermRing.analytic h').mono fun _ ha => (Complex.ofRealCLM.analyticAt _).comp ha
  | add _ _ ih ik => exact (ih.and ik).mono fun _ hx => hx.1.add hx.2
  | mul _ _ ih ik => exact (ih.and ik).mono fun _ hx => hx.1.mul hx.2
  | congr _ he ih =>
    apply eventually_bind.mpr
    filter_upwards [ih.filter_mono B.ranges_le_nearby,eventually_bind.mp he] with x hx he
    exact (hx.congr he).eventually_analyticAt

theorem Linked.native_slope_mem (hf : G.Native bg f) (v : B.X × B.Y) :
    G.Native bg (slope f v) := by
  induction hf with
  | input hf => exact h.native_diff_input hf v
  | real h' =>
    refine (Native.real (Box.GermRing.partials h' v)).congr ?_
    filter_upwards [Box.GermRing.analytic h'] with x hx
    exact (DFunLike.congr_fun (Complex.ofRealCLM.hasFDerivAt.comp x hx.differentiableAt.hasFDerivAt).fderiv v).symm
  | add hf hg ih ik =>
    refine (ih.add ik).congr ?_
    filter_upwards [h.native_hol hf,h.native_hol hg] with x hx hy
    simp only [Pi.add_apply,slope,fderiv_add hx.differentiableAt hy.differentiableAt,add_apply]
  | mul hf hg ih ik =>
    refine ((hf.mul ik).add (hg.mul ih)).congr ?_
    filter_upwards [h.native_hol hf,h.native_hol hg] with x hx hy
    simp only [Pi.add_apply,Pi.mul_apply,slope,fderiv_mul hx.differentiableAt hy.differentiableAt,add_apply,smul_apply,smul_eq_mul]
  | congr _ he ih =>
    refine ih.congr (eventually_bind.mpr ?_)
    filter_upwards [eventually_bind.mp he] with x hx
    exact (Filter.EventuallyEq.fderiv (𝕜 := ℝ) hx).mono fun _ ht => congrArg (fun d => d v) ht

theorem Linked.native_full {f : B.Scalar} (hf : G.Native bg (Complex.ofReal ∘ f)) : f ∈ (G.presented bg).full := by
  let P := fun f : B.Scalar => G.Native bg (Complex.ofReal ∘ f)
  have ha (f : B.Scalar) (hf : P f) : ∀ᶠ x in B.nearby, AnalyticAt ℝ f x :=
    (h.native_hol hf).mono fun _ hx => (Complex.reCLM.analyticAt _).comp hx
  refine Box.GermRing.closed (P := P) ?_ ha ?_ hf
  · intro f hf
    obtain ⟨U,⟨J,hj,hu⟩,he⟩ := h.native_rep hf
    exact ⟨U,J,hj,hu,he⟩
  intro f hf v
  refine (h.native_slope_mem hf v).congr ?_
  filter_upwards [ha f hf] with x hx
  exact DFunLike.congr_fun (Complex.ofRealCLM.hasFDerivAt.comp x hx.differentiableAt.hasFDerivAt).fderiv v

theorem Linked.model_full {f : B.Scalar} {J : Set (ComplexSpace B.Y)} (P : D.M.Model bg J)
    (hj : J ∈ 𝓝 (incline B.Y B.b))
    (he : P.value ∘ G.pointAt (incline B.Y) Prod.snd =ᶠ[B.nearby] Complex.ofReal ∘ f) :
    f ∈ (G.presented bg).full :=
  h.native_full ((Native.input (P.displaced hj)).congr he)

end Hilbert16.Insertion.StateGraph


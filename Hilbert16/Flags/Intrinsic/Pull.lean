module

public import Hilbert16.Flags.Intrinsic.Generated

@[expose] public section

/-! Pulling a marked algebra across a map needs only the corresponding
pull of the seeds and the elementary generators. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination.Chart
open Box.GermRing
variable {B : Box} (C : Chart) (R : B.GermRing) (g : B.X × B.Y → C.box.X × C.box.Y)

def inputs (h : Tendsto g B.nearby C.box.nearby) : C.box.GermRing where
  ring :=
    { carrier := {f | f ∘ g ∈ R.ring}
      zero_mem' := R.ring.zero_mem
      one_mem' := R.ring.one_mem
      add_mem' := fun hu hv => R.ring.add_mem hu hv
      mul_mem' := fun hu hv => R.ring.mul_mem hu hv
      neg_mem' := fun hu => R.ring.neg_mem hu }
  germ hf he := R.germ hf (he.comp_tendsto h)
  constants c := R.constants c

variable {C R g} {f : C.Scalar}

lemma inputs_operate (h : Tendsto g B.nearby C.box.nearby) (ho : R.Operates) : (C.inputs R g h).Operates := by
  intro I _ F b s hf ht hs
  exact ho (F:=F ∘ g) hf (ht.comp h) hs

lemma generated_pull (h : Tendsto g B.nearby C.box.nearby)
    (hp : C.Contains (C.inputs R g h)) (hf : f ∈ C.generated.ring) : f ∘ g ∈ R.ring :=
  hf _ hp

lemma generated_lift {u : B.X × B.Y →L[ℝ] C.box.X × C.box.Y}
    (h : Tendsto g B.nearby C.box.nearby) (ha : ∀ x,AnalyticAt ℝ g x) (hd : ∀ x,HasFDerivAt g u x)
    (hp : C.Contains (C.inputs R g h)) (hf : f ∈ C.generated.full) : f ∘ g ∈ R.full := by
  intro k
  induction k generalizing f with
  | zero => exact ⟨generated_pull h hp (mem hf),(h.eventually (analytic hf)).mono fun _ hx => hx.comp (ha _)⟩
  | succ k ih =>
    refine ⟨ih hf,fun v => (ih (partials hf (u v))).congr ?_⟩
    filter_upwards [h.eventually (analytic hf)] with x hx
    exact (DFunLike.congr_fun (hx.differentiableAt.hasFDerivAt.comp x (hd x)).fderiv v).symm

lemma generated_sub (σ : ℕ → ℕ) (hs : StrictMono σ) :
    (C.sub σ hs).generated.full = C.generated.full := by
  let E := C.sub σ hs
  let a := ContinuousLinearMap.id ℝ (C.box.X × C.box.Y)
  have P : C.Contains (C.inputs E.generated a tendsto_id) :=
    ⟨inputs_operate tendsto_id E.generates.operates,E.generates.ordinary,E.generates.powers,E.generates.seeds⟩
  have Q : E.Contains (E.inputs C.generated a tendsto_id) :=
    ⟨inputs_operate tendsto_id C.generates.operates,C.generates.ordinary,C.generates.powers,C.generates.seeds⟩
  exact le_antisymm (fun _ h => generated_lift (R:=C.generated) (g:=a) (C:=E) tendsto_id (a.analyticAt) (fun _ => a.hasFDerivAt) Q h)
    (fun _ h => generated_lift (R:=E.generated) (g:=a) (C:=C) tendsto_id (a.analyticAt) (fun _ => a.hasFDerivAt) P h)

end Hilbert16.Elimination.Chart

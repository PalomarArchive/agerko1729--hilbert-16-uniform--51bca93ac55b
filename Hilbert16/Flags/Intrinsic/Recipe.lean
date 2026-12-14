module

public import Hilbert16.Flags.Intrinsic.RootOnBlur

@[expose] public section

/-! A raw presentation needs to replay one fixed independent
parameter and one regular scalar solve. Analytic substitution
at a bounded tuple will be recovered by iterating those steps. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Elimination.Box.GermRing
variable {B : Box} {R S : B.GermRing}

def Ordinary (R : B.GermRing) :=
  ∀ {g : B.Y → ℝ},AnalyticAt ℝ g B.b → g ∘ Prod.snd ∈ R.ring

lemma Ordinary.full (h : R.Ordinary) {s : B.Y → ℝ} (hs : AnalyticAt ℝ s B.b) :
    s ∘ Prod.snd ∈ R.full := by
  let P := fun f : B.Scalar => ∃ g : B.Y → ℝ,AnalyticAt ℝ g B.b ∧ g ∘ Prod.snd =ᶠ[B.nearby] f
  have he : Tendsto Prod.snd B.nearby (𝓝 B.b) :=
    Box.tendsto_nearby tendsto_snd (.of_forall fun _ => continuousAt_snd)
  refine closed (P:=P) ?_ ?_ ?_ ⟨s,hs,.rfl⟩
  · rintro _ ⟨g,hg,hf⟩
    exact R.germ (h hg) hf
  · rintro _ ⟨g,hg,hf⟩
    refine eventually_bind.mpr ?_
    filter_upwards [(he.eventually hg.eventually_analyticAt).filter_mono B.ranges_le_nearby,eventually_bind.mp hf] with x hx hf
    exact ((hx.comp analyticAt_snd).congr hf).eventually_analyticAt
  rintro f ⟨g,hg,hf⟩ v
  refine ⟨Scales.diff g v.2,Scales.analytic_diff hg _,?_⟩
  have hd : fderiv ℝ (g ∘ Prod.snd) =ᶠ[B.nearby] fderiv ℝ f := by
    exact eventually_bind.mpr ((eventually_bind.mp hf).mono fun _ he => Filter.EventuallyEq.fderiv (𝕜:=ℝ) he)
  filter_upwards [he.eventually hg.eventually_analyticAt,hd] with x hx hd
  change fderiv ℝ g x.2 v.2 = fderiv ℝ f x v
  rw [← hd,(hx.differentiableAt.hasFDerivAt.comp x hasFDerivAt_snd).fderiv]
  rfl

lemma full_of_le (h : R.full ≤ S.ring) : R.full ≤ S.full :=
  fun _ hf => closed (P:=fun f => f ∈ R.full) (fun _ h' => h h') (fun _ h' => analytic h') (fun _ h' => partials h') hf

end Hilbert16.Elimination.Box.GermRing

namespace Hilbert16.Insertion
open Elimination Box.GermRing

def Parameter.fixed (c : ℝ) : Parameter := ⟨id,strictMono_id,fun _ => c,c,tendsto_const_nhds⟩

namespace StateGraph

structure Recipe where
  valid : ∀ {α D B}, StateGraph (α:=α) D B → B.GermRing → Prop
  ordinary : ∀ {α D B} {G : StateGraph (α:=α) D B} {R},valid G R → R.Ordinary
  report : ∀ {α D B} {G : StateGraph (α:=α) D B} {R},valid G R → G.Reports R
  initial : ∀ {α D B} {G : StateGraph (α:=α) D B},G.AffineState →
    ∃ R bg,valid G R ∧ G.Linked bg ∧ ∀ {f},G.InitialValue bg (Complex.ofReal ∘ f) → f ∈ R.ring
  trial : ∀ {α D B} {G : StateGraph (α:=α) D B} {R},valid G R → ∀ c,
    ∃ S,valid ((Parameter.fixed c).graph G) S ∧ ∀ f ∈ R.full,f ∘ (Parameter.fixed c).old B ∈ S.ring
  solve : ∀ {α D B} {G : StateGraph (α:=α) D B} {P H F u R},
    G.RealPivot P H F u → valid H R → F ∈ R.full →
    ∃ S,valid G S ∧ ∀ f ∈ R.full,f ∘ P.sectionAt u ∈ S.ring

variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B} {R : B.GermRing} (F : Recipe)

lemma Recipe.read (hr : F.valid G R) {g : B.Y → ℝ} (hg : AnalyticAt ℝ g B.b) : g ∘ Prod.snd ∈ R.full :=
  Ordinary.full (F.ordinary hr) hg

theorem Recipe.with_trial (hr : F.valid G R) (c : ℝ) :
    ∃ S,F.valid ((Parameter.fixed c).graph G) S ∧ ∀ f ∈ R.full,f ∘ (Parameter.fixed c).old B ∈ S.full := by
  obtain ⟨S,hs,hh⟩ := F.trial hr c
  refine ⟨S,hs,?_⟩
  let p := (Parameter.fixed c).old B
  have ht := ((Parameter.fixed c).cover G).ambient
  intro f hf k
  induction k generalizing f with
  | zero => exact ⟨hh f hf,(ht.eventually (Box.GermRing.analytic hf)).mono fun _ hx => hx.comp (p.analyticAt _)⟩
  | succ k ih =>
    refine ⟨ih f hf,fun v => (ih _ (partials hf (p v))).congr ?_⟩
    filter_upwards [ht.eventually (Box.GermRing.analytic hf)] with x hx
    exact (DFunLike.congr_fun (hx.differentiableAt.hasFDerivAt.comp x p.hasFDerivAt).fderiv v).symm

end StateGraph
end Hilbert16.Insertion

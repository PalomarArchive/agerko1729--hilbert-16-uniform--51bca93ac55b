module

public import Hilbert16.Flags.PresentedRegular

@[expose] public section

/-! Elimination of a contact of arbitrary finite order when
the linked backgrounds project along its distinguished axis. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α : Type} {B : Box} {D : System α} {G : StateGraph D B}
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ}

structure Linked (G : StateGraph D B) (bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ) : Prop where
  analytic : ∀ i, D.M.dep i → AnalyticAt ℂ (bg i) (incline B.Y B.b)
  agrees : ∀ᶠ w in B.nearby, ∀ i, D.M.dep i → bg i (incline B.Y w.2) = D.bg i (G.state w)

lemma linked_initial (ht : D.Total) : (initial D ht).Linked D.complexBG :=
  ⟨fun i _ => D.analytic_complexBG i _,.of_forall fun w i _ => D.complexBG_eq i w.2⟩

variable (h : G.Linked bg) {f : B.Scalar}
include h

lemma Linked.probe : G.Probe (incline B.Y) bg Prod.snd :=
  (standard_linked h.analytic h.agrees).probe

lemma Linked.differential : G.W.Differential := by
  apply IndependentBG.differential
  intro i hi
  exact ⟨Complex.re ∘ bg i ∘ incline B.Y,(Complex.reCLM.analyticAt _).comp
    (((h.analytic i hi).restrictScalars (𝕜 := ℝ)).comp ((incline B.Y).analyticAt _)),
    h.agrees.mono fun _ hx => (congrArg Complex.re (hx i hi)).symm⟩

theorem Linked.normalized (hf : f ∈ (G.presented bg).full) :
    B.Identical f ∨ ∃ H : G.W.First f, G.W.normalize H.order f ∈ (G.presented bg).full ∧
      B.Limits (G.W.normalize H.order f) H.coeff := by
  rcases h.probe.presented_order (Box.GermRing.mem hf) with he | ⟨⟨H⟩⟩
  · exact Or.inl (Box.identical_of_nearby he)
  have hr := h.probe.presented_normalize h.differential hf H.order
  exact Or.inr ⟨H,hr,(h.probe.presented_differentiated hr).limits H.analytic H.limit⟩

variable {F : B.Scalar} {A : B.Axis} {m : ℕ} (C : A.Contacts F m)

theorem Linked.lower (hf : F ∈ (G.presented bg).full)
    (hp : ∀ᶠ z in 𝓝 (incline A.E A.b,(A.t:ℂ)), ∀ i,
      D.M.dep i → bg i (A.complexRead z) = bg i (A.complexBase z.1)) :
    ∃ H : StateGraph D A.rest, H.c = G.c ∧ H.push =ᶠ[A.rest.nearby] G.push ∘ embed C ∧
      H.Linked (fun i => bg i ∘ A.complexBase) ∧
      ∀ f ∈ (G.presented bg).full, f ∘ embed C ∈ (H.presented (fun i => bg i ∘ A.complexBase)).full := by
  obtain ⟨H,hc,hh⟩ := G.lower C
  have hu : H.push =ᶠ[A.rest.nearby] G.push ∘ embed C := eventually_bind.mpr hh
  have hw : A.Aligned G.W H.W C.base := fun i => hu.symm.fun_comp (D.W.Z i)
  have hv := A.root_contact C
  have ht : Tendsto Prod.snd A.rest.nearby (𝓝 A.b) :=
    Box.tendsto_nearby tendsto_snd (.of_forall fun _ => continuousAt_snd)
  have ha := (((incline A.E).continuous.continuousAt.tendsto.comp ht).prodMk_nhds
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hv.near_limit)).eventually hp
  have hg : H.Linked (fun i => bg i ∘ A.complexBase) := by
    refine ⟨fun i hi => (h.analytic i hi).comp_of_eq (A.analytic_complexBase _) A.complexBase_at,?_⟩
    filter_upwards [hu,hv.nearby.eventually h.agrees,ha] with w hu hl he i hi
    have h₀ := (he i hi).symm
    simp only [comp_apply,A.complexRead_eq] at h₀
    exact (h₀.trans (hl i hi)).trans (congrArg (Complex.ofReal ∘ D.bg i ∘ Prod.snd) hu.symm)
  exact ⟨H,hc,hu,hg,fun _ ht => h.probe.presented_full_pull (Box.GermRing.jet hf (m-1) A.dir) hv hw hg.probe hp ht⟩

end Hilbert16.Insertion.StateGraph



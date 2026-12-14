module

public import Hilbert16.Elimination.Initial

@[expose] public section

/-!
# Global range of a logged coordinate chart

The domain of the chart here imposes only positivity of the
logged nodes. The domains of a subsequent recipe can of course
be smaller. Analytic continuation from the open chart image,
in the order in which the nodes were logged, shows that the
inverse satisfies every positivity condition.
-/

noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Elimination.Flagged
open Flags
variable {ι : Type} [Fintype ι] {a : ℕ → ι → ℝ} (C : Flagged a)

private def extendible : Submodule ℝ ((ι → ℝ) → ℝ) where
  carrier := {x | ∃ F : C.box.Scalar, (∀ q, AnalyticAt ℝ F q) ∧
    ∀ v ∈ C.frame.domain, F (C.coords v) = x v}
  zero_mem' := ⟨0,fun _ => analyticAt_const,fun _ _ => rfl⟩
  add_mem' := by
    rintro _ _ ⟨f,hf,he⟩ ⟨g,hg,hh⟩
    exact ⟨f+g,fun _ => (hf _).add (hg _),fun v hv => congrArg₂ (·+·) (he v hv) (hh v hv)⟩
  smul_mem' := by
    rintro t _ ⟨f,hf,he⟩
    exact ⟨t • f,fun _ => (hf _).const_smul,fun v hv => congrArg (t • ·) (he v hv)⟩

private theorem ext_log {x} (hx : x ∈ C.frame.dependent) : log x ∈ C.extendible := by
  have h₁ : 1 ∈ C.extendible := ⟨1,fun _ => analyticAt_const,fun _ _ => rfl⟩
  have hg := C.layout.valid
  have h : Submodule.span ℝ (↑C.frame.nodes : Set ((ι → ℝ) → ℝ)) ≤ C.extendible := by
    refine hg.back_substitute _ h₁ ?_ ?_
    · intro z hz
      let E := separate C.layout.valid
      let P : C.frame.Space →L[ℝ] ℝ := ContinuousLinearMap.proj (⟨z,hz⟩ : C.frame.coords)
      let L := P.comp E.symm.toContinuousLinearMap
      refine ⟨L,L.analyticAt,fun v _ => ?_⟩
      change P (E.symm (E (C.frame.chart v))) = z v
      rw [E.symm_apply_apply]
      rfl
    · rintro z hz ⟨F,hF,he⟩
      exact ⟨Real.exp ∘ F,fun _ => (hF _).rexp,fun v hv =>
        (congrArg Real.exp (he v hv)).trans (Real.exp_log (hv _ hz))⟩
  refine Submodule.span_le.mpr ?_ (hg.triangular _ hx)
  rintro z ((⟨hz,_⟩ | hz) | rfl)
  · exact h (Submodule.subset_span (Finset.mem_union_left _ hz))
  · exact h (Submodule.subset_span (Finset.mem_union_right _ hz))
  · exact h₁

private theorem extend {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : C.box.X × C.box.Y → E} (hf : ∀ q, AnalyticAt ℝ f q)
    (hg : ∀ q, AnalyticAt ℝ g q) (he : ∀ v ∈ C.frame.domain, f (C.coords v) = g (C.coords v)) :
    f = g := by
  obtain ⟨i,hi⟩ := C.domain.exists
  have h : f =ᶠ[𝓝 (C.box.atHit i)] g := by
    filter_upwards [C.openImage.eventually_mem (show C.box.atHit i ∈ _ from ⟨_,hi,rfl⟩)] with q hq
    obtain ⟨v,hv,rfl⟩ := hq
    exact he v hv
  have hf' : AnalyticOnNhd ℝ f univ := fun q _ => hf q
  exact funext fun q => hf'.eqOn_of_preconnected_of_eventuallyEq (fun z _ => hg z)
    isPreconnected_univ (mem_univ _) h (mem_univ q)

theorem back_mem (q : C.box.X × C.box.Y) : C.back q ∈ C.frame.domain := by
  suffices h : ∀ g, Frame.Reaches (map (a ∘ C.σ) atTop) C.first g → g.dependent ⊆ C.frame.dependent →
      ∀ q, C.back q ∈ g.domain from h _ C.reached (Finset.Subset.refl _) q
  intro g hr
  induction hr with
  | refl _ => simp [Frame.domain,C.initial.dep]
  | @step k g x r hk hi _ ih =>
    intro hm
    rw [hi.dependent,Finset.insert_subset_iff] at hm
    have hp := ih hm.2
    obtain ⟨F,hF,he⟩ := C.ext_log hm.1
    have hx : x ∈ k.nodes := Finset.mem_union_left _ (Finset.mem_sdiff.mp hi.source).1
    have h : x ∘ C.back = Real.exp ∘ F := C.extend
      (fun q => (hk.nodes_analytic C.initial (hp q) x hx).comp (C.analytic_back q))
      (fun q => (hF q).rexp) (by
        intro v hv
        simp only [comp_apply,C.back_coords hv,he v hv]
        exact (Real.exp_log (hv _ hm.1)).symm)
    intro q z hz
    rw [hi.dependent,Finset.mem_insert] at hz
    rcases hz with rfl | hz
    · exact (Real.exp_pos (F q)).trans_eq (congrFun h q).symm
    exact hp q _ hz

@[simp] theorem coords_back (q : C.box.X × C.box.Y) : C.coords (C.back q) = q := by
  have he : C.coords ∘ C.back = id := C.extend
    (fun q => ((split C.frame).analyticAt _).comp
      ((C.reached.chart_analytic C.initial _ (C.back_mem q)).comp (C.analytic_back q)))
    (fun _ => analyticAt_id) (fun v hv => by simp only [comp_apply,C.back_coords hv,id_eq])
  exact congrFun he q

end Hilbert16.Elimination.Flagged

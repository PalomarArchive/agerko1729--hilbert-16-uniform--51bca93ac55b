module

public import Hilbert16.Elimination.Flag

@[expose] public section

/-!
# Pullback to all independent flag coordinates

The inverse exists and is analytic on the entire coordinate
space. Its local injectivity is used only near the image of
the charts where the logarithms are defined.
-/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination
variable {ι : Type} [Fintype ι] {a : ℕ → ι → ℝ}

theorem flagged_of_escape {Y : Type*} [NormedAddCommGroup Y] {q : (ι → ℝ) → Y}
    (hc : Continuous q) (he : Tendsto (fun i => ‖q (a i)‖) atTop atTop) :
    Nonempty (Flagged a) := by
  by_cases h : ∃ i, ¬ BddAbove (range (fun j => |a j i|))
  · exact flagged_of_unbounded h.choose_spec
  push Not at h
  choose r hr using h
  have hm (i : ℕ) : a i ∈ Icc (-r) r := by
    have hu (j : ι) := abs_le.mp (hr j ⟨i,rfl⟩)
    exact ⟨fun j => (hu j).1,fun j => (hu j).2⟩
  obtain ⟨x,_,σ,hs,hx⟩ := isCompact_Icc.tendsto_subseq hm
  exact (not_tendsto_nhds_of_tendsto_atTop (he.comp hs.tendsto_atTop) _
    ((hc.norm.tendsto _).comp hx)).elim

namespace Flagged
variable (C : Flagged a)

def back : C.box.X × C.box.Y → ι → ℝ :=
  (C.reached.exists_inverse C.initial).choose ∘ (separate C.layout.valid).symm

theorem analytic_back (v) : AnalyticAt ℝ C.back v :=
  ((C.reached.exists_inverse C.initial).choose_spec.1 _).comp ((separate C.layout.valid).symm.analyticAt _)

theorem back_coords {x} (hx : x ∈ C.frame.domain) : C.back (C.coords x) = x := by
  change (C.reached.exists_inverse C.initial).choose
    ((separate C.layout.valid).symm (separate C.layout.valid (C.frame.chart x))) = x
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact (C.reached.exists_inverse C.initial).choose_spec.2 x hx

theorem openImage : IsOpen (C.coords '' C.frame.domain) := by
  let E := separate C.layout.valid
  have he := E.toHomeomorph.isOpenMap _ (C.reached.diffeomorphism C.initial).2.2.1
  rw [← image_comp] at he
  exact he

theorem back_inj : InjOn C.back (C.coords '' C.frame.domain) := by
  rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ he
  rw [C.back_coords hp,C.back_coords hq] at he
  rw [he]

theorem hit (i : ℕ) : C.box.atHit i = C.coords (a (C.σ i)) := rfl

theorem domain : ∀ᶠ i in atTop, a (C.σ i) ∈ C.frame.domain := C.layout.valid.domain_mem

/-- The scalar can contain nonvanishing factors and cleared
denominators. Equivalence of its zero set is a local condition. -/
def lift {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [Zero W]
    (e : (ι → ℝ) ≃L[ℝ] V) (K : V → W) (G : C.box.Scalar)
    (he : ∀ᶠ i in atTop, ∀ᶠ v in 𝓝 (C.box.atHit i), G v = 0 ↔ K (e (C.back v)) = 0) :
    C.box.Lift G K (e ∘ a) where
  σ := C.σ
  inc := C.inc
  proj := e ∘ C.back
  hit := C.domain.mono fun i hi => by
    simp only [comp_apply,C.hit,C.back_coords hi]
  cont := Eventually.of_forall fun _ => e.continuous.continuousAt.comp (C.analytic_back _).continuousAt
  germ := by
    filter_upwards [C.domain,he] with i hi he
    have hv : C.box.atHit i ∈ C.coords '' C.frame.domain := ⟨_,hi,rfl⟩
    filter_upwards [he,C.openImage.eventually_mem hv] with v he hv'
    exact ⟨he,fun _ h => C.back_inj hv' hv (e.injective h)⟩

end Flagged
end Hilbert16.Elimination

module

public import Hilbert16.Flags.MobileLower
public import Hilbert16.Flags.AffineAxis

@[expose] public section

/-! Pullback through a scalar center in every direction on
a starting flag. In the transverse case the graph need no
longer have independent backgrounds. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Box.GermRing
variable {α : Type} {D : System α} {B : Box} {G H₀ : StateGraph D B}
  {A : B.Axis} {F : B.Scalar} {m : ℕ}

theorem AffineAxis.lower {bg} (ha : G.AffineAxis A) (hr : G.Approximates H₀ bg) (hm : G.Motion)
    (C : A.Contacts F m) (hf : F ∈ G.chart.mobile.full) :
    ∃ H : StateGraph D A.rest, H.c = G.c ∧ H.push =ᶠ[A.rest.nearby] G.push ∘ embed C ∧ H.Motion ∧
      ∀ f ∈ G.chart.mobile.full, f ∘ embed C ∈ H.chart.mobile.full := by
  rcases ha.split with ha|ha
  · exact ha.mobile_lower hm C hf
  obtain ⟨H,hc,hh⟩ := G.lower C
  have hu : H.push =ᶠ[A.rest.nearby] G.push ∘ embed C := eventually_bind.mpr hh
  have hv := A.root_contact C
  have ht : ∀ f ∈ G.chart.mobile.full, f ∘ embed C ∈ H.chart.mobile.full :=
    fun _ ht => hr.mobile_pull (Box.GermRing.jet hf (m-1) A.dir) hv (ha.projects hv hu).1 ht
  exact ⟨H,hc,hu,hm.restrict hu ht,ht⟩

lemma affine_initial (ht : D.Total) (A : D.box.Axis) : (initial D ht).AffineAxis A := by
  intro i _
  let p := (D.affine_bg i).choose
  let c := (D.affine_bg i).choose_spec.choose
  let g := fun y => D.bg i (A.read (y,0))
  have hg : AnalyticAt ℝ g A.b :=
    (D.bg_analytic _ _).comp (analyticAt_const.add ((A.e.analyticAt _).comp (analyticAt_id.prod analyticAt_const)))
  refine ⟨g,p A.dir,hg,.of_forall fun w => ?_⟩
  let u := A.coords w.2
  have he : w.2 = A.read (u.1,0) + u.2 • A.dir := by
    rw [← A.read_coords w.2]
    change A.origin + A.e u = A.origin + A.e (u.1,0) + u.2 • A.e (0,1)
    rw [add_assoc,← map_smul,← map_add]
    simp
  change p w.2 + c = p (A.read (u.1,0)) + c + p A.dir * u.2
  rw [he,map_add,map_smul,smul_eq_mul]
  ring

theorem initial_mobile_lower (ht : D.Total) {A : D.box.Axis} {F : D.box.Scalar}
    (C : A.Contacts F m) (hf : F ∈ (initial D ht).chart.mobile.full) :
    ∃ H : StateGraph D A.rest, H.c = (initial D ht).c ∧ H.push =ᶠ[A.rest.nearby] (initial D ht).push ∘ embed C ∧
      H.Motion ∧ ∀ f ∈ (initial D ht).chart.mobile.full, f ∘ embed C ∈ H.chart.mobile.full :=
  (affine_initial ht A).lower (linked_initial ht).approximates (motion_initial ht) C hf

end Hilbert16.Insertion.StateGraph


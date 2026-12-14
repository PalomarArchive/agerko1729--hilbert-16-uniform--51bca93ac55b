module

public import Hilbert16.Insertion.ReplicaTube

@[expose] public section

/-! For each prescribed accuracy a fixed Taylor depth works
along the whole tail. Only the additional inputs move. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) {α : Type} {D : System α}

open Reexpansion
variable {C} {B : Vertex K} {T : B.fields} {L : HitFloor}
    (v : View C.lower {C.C.H} B L T) (s : v.Surface)

def input := v.p ∘ B.box.atHit
theorem input_goes : Tendsto (input v) atTop (v.W.ranges v.c) := v.goes.comp B.box.hits

abbrev Trials (t : C.Raised (input_goes v)) := C.Replica (input_goes v) t s.F

theorem exists_trials (d : K.Differential) (w : K.WidthRules) (h : Core X.box.ranges X.graph.state)
    (t : C.Raised (input_goes v)) : Nonempty (Trials v s t) :=
  C.replica (input_goes v) t s.F d w h s.raw

variable {v s} {t : C.Raised (input_goes v)} (r : Trials v s t)
    (d : K.Differential) (w : K.WidthRules) (h : Core X.box.ranges X.graph.state)
    (sq : s.Square (D := A.rest) v.W.original)
    {σ τ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) (hτ : Tendsto τ atTop atTop)
    (orig : ∀ᶠ i in atTop, v.address (B.box.atHit (τ i)) = A.rest.atHit (σ i))
    {M : ℝ} {N : HitFloor} (hv : N.Visible (L.r ∘ τ))
    (hm : ∀ᶠ i in atTop, |C.site.w (σ i)| ≤ M * N.r i)
include d w h sq hσ hτ orig hv hm

theorem Trials.active :
    ∃ y : ℕ × ℕ → v.W.Inputs, (lifts N).Negligible (fun i => y i - input v (τ i.2)) ∧
      ∀ᶠ i in depths (atTop : Filter ℕ),
        v.W.original (y i) = A.rest.atHit (σ i.2) ∧
        (C.upper v.W).original (C.raise v.W (y i,A.z (σ i.2))) = X.box.atHit (σ i.2) ∧
        r.value i.1 (C.raise v.W (y i,A.z (σ i.2))) = 0 := by
  have he (i) : A.put (A.rest.atHit i,A.z i) = X.box.atHit i := Prod.ext rfl (A.read_coords _)
  have hx := (input_goes v).comp hτ
  have ht := A.z_limit.comp hσ
  have hw : ∀ᶠ i in atTop, |pivot C.C (A.put (v.W.original (input v (τ i)),A.z (σ i)))| ≤ M * N.r i := by
    filter_upwards [orig,hm] with i hi hm
    rw [show v.W.original (input v (τ i)) = _ from hi,he,read_pivot]
    exact hm
  have hz : ∀ᶠ i in atTop, s.F (input v (τ i)) = 0 :=
    (B.box.hits.comp hτ).eventually (s.zero.filter_mono B.box.ranges_le_nearby)
  have ha := r.approaches d w h N hx ht hw hz
  obtain ⟨y,hy,hj⟩ := s.correct sq (hτ.comp (anchors atTop)) (lifts N) (hv.pull (anchors atTop)) ha
  refine ⟨y,hy,?_⟩
  filter_upwards [hj,(anchors atTop).eventually orig] with i hi ho
  have hu : v.W.original (y i) = A.rest.atHit (σ i.2) := hi.1.trans ho
  refine ⟨hu,?_,?_⟩
  · rw [C.raise_original,hu,he]
  rw [← C.raised_put (input_goes v)]
  exact hi.2

end Hilbert16.Insertion.Vertex.Centre

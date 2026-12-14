module

public import Hilbert16.Insertion.Stack

@[expose] public section

/-! Order of the solves on sequences reaching the current graph
and preserving the visibility of its old denominators. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}

def Vertex.native (X : Vertex K) := X.graph.free.prodCongr (ContinuousLinearEquiv.refl ℝ X.box.Y)

namespace View
variable {T : Y.fields} {J N : HitFloor} {g : Y.points → X.points}
  {v : View B S X L U} {w : View B S Y J T}
  {x : ℕ → X.points} {y : ℕ → Y.points}

def states (v : View B S X L U) := Prod.snd ∘ v.p ∘ X.native.symm

theorem states_eq (v : View B S X L U) : v.W.trace v.states ∘ X.native =ᶠ[X.box.nearby] v.p := by
  filter_upwards [v.agree] with z hz
  have he := congrArg Prod.fst hz
  exact Prod.ext he.symm (congrArg (Prod.snd ∘ v.p) (X.native.symm_apply_apply z))

structure Arrives (v : View B S X L U) (N : HitFloor) (x : ℕ → X.points) : Prop where
  limit : Tendsto x atTop X.box.ranges
  visible : ∀ f ∈ v.W.ring S, Divisor X.chart L (f ∘ v.p) → N.Visible (f ∘ v.p ∘ x)

theorem Arrives.hits (v : View B S X L U) : v.Arrives L X.box.atHit :=
  ⟨X.box.hits,fun _ _ h => h.visible⟩

theorem Project.arrives (h : Project v w g) (hg : Tendsto g Y.box.ranges X.box.ranges) (hy : w.Arrives N y) :
    v.Arrives N (g ∘ y) := by
  refine ⟨hg.comp hy.limit,fun f hf hv => ?_⟩
  have ht := hy.visible _ (h.proj.raw S hf) (h.divisor hf hv)
  exact ht.congr (hy.limit.eventually ((h.square.fun_comp f).filter_mono Y.box.ranges_le_nearby))

def Surface.Ordered (s : v.Surface) := ∀ {N x}, v.Arrives N x → v.W.Stack s.F N v.states (X.native ∘ x)

theorem Surface.ordered_start (B : Vertex K) (S : B.fields) (L : HitFloor) : (Surface.start B S L).Ordered := by
  intro N x hx
  let : Unique ((Fin 0 → ℝ) × (Fin 0 → ℝ)) := ⟨⟨0⟩,fun _ => Subsingleton.elim _ _⟩
  let e : B.box.Y ≃L[ℝ] (View.start B S L).W.Ord := (ContinuousLinearEquiv.prodUnique ℝ B.box.Y ((Fin 0 → ℝ) × (Fin 0 → ℝ))).symm
  have he : (View.start B S L).states = e ∘ Prod.snd := by
    funext z; exact Prod.ext rfl (Subsingleton.elim (α := ((Fin 0 → ℝ) × (Fin 0 → ℝ))) _ _)
  rw [he]; exact .start e _

theorem Surface.Ordered.same {s : v.Surface} (h : s.Ordered) {T : X.fields}
    (ht : ∀ f ∈ T, Cleared (D := X.chart) (v.W.ring S) L v.p f) : (s.same ht).Ordered :=
  fun hx => h ⟨hx.limit,hx.visible⟩

theorem Surface.Ordered.sub {s : v.Surface} (h : s.Ordered) (σ) (hi : StrictMono σ) : (s.sub σ hi).Ordered := by
  intro N x hx
  have hr := (Program.sub X L U σ hi).reads
  let t : Project v (v.sub σ hi) id := ⟨.same v.W,hr.nearby,.rfl,hr.preserves (L.pull hi.tendsto_atTop).visible_r⟩
  exact h (t.arrives tendsto_id hx)

end View

end Hilbert16.Insertion

module

public import Hilbert16.Insertion.UpperJets

@[expose] public section

/-! One vector of Taylor polynomials for a finite simultaneous
system. The formula contains no anchor-dependent coefficients. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) {α : Type} {D : System α}
variable {W : Workspace C.lower D} {c : W.slots.V × W.P} {p : ℕ → W.Inputs}
  (h : Tendsto p atTop (W.ranges c))

open Reexpansion
variable (T : C.Raised h) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : W.Inputs → E)

structure Replica where
  term : Fin (Module.finrank ℝ E) → (C.upper W).Inputs → ℝ
  unit : ∀ i, C.UpTerm h (term i)
  eq : ∀ i, (Module.finBasis ℝ E).coord i ∘ f =ᶠ[(C.raisedAxis h).rest.nearby] term i ∘ StateGraph.embed T

variable (d : K.Differential) (w : K.WidthRules) (hb : Core X.box.ranges X.graph.state)
include d w hb in
theorem replica (hf : ∀ a : E →L[ℝ] ℝ, a ∘ f ∈ W.ring {C.C.H}) :
    Nonempty (C.Replica h T f) := by
  have hg i := C.extend_term h T d w hb (hf ((Module.finBasis ℝ E).coord i).toContinuousLinearMap)
  choose u hu he using hg
  exact ⟨u,hu,he⟩

namespace Replica
variable {C h T f} (r : C.Replica h T f)

def value (n : ℕ) (z : (C.upper W).Inputs) := ∑ j, rebuild T (r.term j) n z • (Module.finBasis ℝ E) j

include d w hb
theorem computed (n : ℕ) (a : E →L[ℝ] ℝ) : C.UpTerm h (a ∘ r.value n) := by
  have he : a ∘ r.value n = ∑ j, rebuild T (r.term j) n * (fun _ => a ((Module.finBasis ℝ E) j)) := by
    funext z; simp [value,map_sum,map_smul]
  rw [he]
  exact (Unscaled.ring _ _).sum_mem fun i _ =>
    (Unscaled.computed T (C.pivot_term h T) (C.inputs_core h d w hb) (r.unit i) n).mul (.constant _)

variable {ι : Type*} {l : Filter ι} (L : Floor l)
    {x : ι → W.Inputs} {t : ι → ℝ} (hx : Tendsto x l (W.ranges c)) (ht : Tendsto t l (𝓝 A.t))
    {M : ℝ} (hm : ∀ᶠ i in l, |pivot C.C (A.put (W.original (x i),t i))| ≤ M * L.r i)
include hx ht hm

theorem jets (k : ℕ) :
    Reexpansion.Jets (lifts L) (x ∘ Prod.snd) (x ∘ Prod.snd) k (fun _ => f)
      (fun i => r.value i.1 ∘ (C.raisedAxis h).plane (t i.2)) := by
  let b := Module.finBasis ℝ E
  let a := fun j (_ : ℕ × ι) z => b.coord j (f z) • b j
  let g := fun j (i : ℕ × ι) z => rebuild T (r.term j) i.1 ((C.raisedAxis h).plane (t i.2) z) • b j
  have hj (j) : Reexpansion.Jets (lifts L) (x ∘ Prod.snd) (x ∘ Prod.snd) k (a j) (g j) :=
    (C.upper_jets h T d w hb L hx ht hm (r.unit j) (r.eq j) k).linear
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (b j))
  have hi (s : Finset (Fin (Module.finrank ℝ E))) :
      Reexpansion.Jets (lifts L) (x ∘ Prod.snd) (x ∘ Prod.snd) k
        (fun i z => ∑ j ∈ s, a j i z) (fun i z => ∑ j ∈ s, g j i z) := by
    induction s using Finset.induction with
    | empty => simp only [Finset.sum_empty]; exact Reexpansion.Jets.const _
    | insert j s hi ih => simp only [Finset.sum_insert hi]; exact (hj _).add ih
  refine (hi Finset.univ).congr ?_ (Eventually.of_forall fun _ => .rfl)
  exact Eventually.of_forall fun i => Eventually.of_forall fun z => b.sum_repr (f z)

end Replica

end Hilbert16.Insertion.Vertex.Centre

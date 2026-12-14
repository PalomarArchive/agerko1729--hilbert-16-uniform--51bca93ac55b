module

public import Hilbert16.Insertion.UpperTerms
public import Hilbert16.Insertion.AxisReadJets

@[expose] public section

/-! At any active height bounded in pivot value by a
multiple of the floor, reverse Taylor gives arbitrary power
accuracy for every fixed request of mixed derivatives. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) {α : Type} {D : System α}
variable {W : Workspace C.lower D} {c : W.slots.V × W.P} {p : ℕ → W.Inputs}
  (h : Tendsto p atTop (W.ranges c))

open Reexpansion
variable (T : C.Raised h) (d : K.Differential) (w : K.WidthRules) (hb : Core X.box.ranges X.graph.state)
    {ι : Type*} {l : Filter ι} (L : Floor l)
    {x : ι → W.Inputs} {t : ι → ℝ} (hx : Tendsto x l (W.ranges c)) (ht : Tendsto t l (𝓝 A.t))
    {M : ℝ} (hm : ∀ᶠ i in l, |pivot C.C (A.put (W.original (x i),t i))| ≤ M * L.r i)
include d w hb hx ht hm

theorem upper_jets {a : W.Inputs → ℝ} {b : (C.upper W).Inputs → ℝ}
    (hu : C.UpTerm h b) (he : a =ᶠ[(C.raisedAxis h).rest.nearby] b ∘ StateGraph.embed T) (k : ℕ) :
    Reexpansion.Jets (lifts L) (x ∘ Prod.snd) (x ∘ Prod.snd) k (fun _ => a)
      (fun i => rebuild T b i.1 ∘ (C.raisedAxis h).plane (t i.2)) := by
  let R := C.raisedAxis h
  have hp := (C.pivot_term h T).core (C.inputs_core h d w hb)
  have hf := hu.core (C.inputs_core h d w hb)
  have hy : Tendsto x l R.rest.ranges := by rw [C.rest_ranges h]; exact hx
  have hz : Tendsto (fun i => R.plane (t i) (x i)) l (C.raisedBox h).ranges :=
    R.put_limit.comp (hy.prodMk ht)
  have hw : ∀ᶠ i in l, |pivot T (R.plane (t i) (x i))| ≤ M * L.r i := by
    filter_upwards [hm] with i hi
    rw [C.raised_pivot h T,comp_apply,Axis.plane,C.raised_put h,C.raise_original]
    exact hi
  have hh := rebuild_jets T L hp hf (x := fun _ i => R.plane (t i) (x i))
     (Eventually.of_forall fun _ => hz) (Eventually.of_forall fun _ => ⟨M,hw⟩) k
  have hv := R.plane_jets (q := x ∘ Prod.snd) (u := t ∘ Prod.snd) hh
  refine hv.congr ?_ (Eventually.of_forall fun _ => .rfl)
  filter_upwards [(hy.comp (anchors l)).eventually (eventually_bind.mp he)] with i hi
  change (b ∘ freeze T) ∘ R.plane (t i.2) =ᶠ[𝓝 (x i.2)] a
  rw [comp_assoc,R.freeze_plane]
  exact EventuallyEq.symm hi

end Hilbert16.Insertion.Vertex.Centre

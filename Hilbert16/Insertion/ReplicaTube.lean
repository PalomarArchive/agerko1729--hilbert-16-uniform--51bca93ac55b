module

public import Hilbert16.Insertion.UpperReplica

@[expose] public section

/-! On the entire correction ball the projected calling
point and hence the pivot value remain fixed. -/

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
namespace Replica
variable {C h T f} (r : C.Replica h T f) (d : K.Differential) (w : K.WidthRules) (hb : Core X.box.ranges X.graph.state)
  {ι : Type*} {l : Filter ι} (L : Floor l)
  {x : ι → W.Inputs} {t : ι → ℝ} (hx : Tendsto x l (W.ranges c)) (ht : Tendsto t l (𝓝 A.t))
  {M : ℝ} (hm : ∀ᶠ i in l, |pivot C.C (A.put (W.original (x i),t i))| ≤ M * L.r i)

def trial (t : ι → ℝ) (i : ℕ × ι) := r.value i.1 ∘ (C.raisedAxis h).plane (t i.2)

include d w hb hx ht hm
theorem approaches (hz : ∀ᶠ i in l, f (x i) = 0) :
    W.Approaches (lifts L) (x ∘ Prod.snd) f (r.trial t) := by
  let U := W.tube L x
  let s := over l U
  let R := overFloor L U
  have hM : ∀ᶠ j in s, |pivot C.C (A.put (W.original j.2,t j.1))| ≤ M * R.r j := by
    apply over_iff.mpr
    filter_upwards [hm] with i hi y hy
    change |pivot C.C (A.put (W.original y,t i))| ≤ M * L.r i
    rw [show W.original y = W.original (x i) from hy.2]
    exact hi
  have hj := (r.jets d w hb R (W.reaches hx L.zero) (ht.comp (Reexpansion.base l U)) hM 1).symm
  have he : Tendsto (fun j : (ℕ × ι) × W.Inputs => (j.1.1,j.1.2,j.2))
      (over (depths l) (W.tube (lifts L) (x ∘ Prod.snd))) (depths s) := by
    intro V hV
    change ∀ᶠ j in over (depths l) (W.tube (lifts L) (x ∘ Prod.snd)), (j.1.1,j.1.2,j.2) ∈ V
    apply over_iff.mpr
    apply (at_depth l).mpr
    exact ((at_depth s).mp hV).mono fun n h => over_iff.mp h
  refine ⟨?_,?_,?_⟩
  · have hd := he.eventually (hj.2.1.mono fun _ h => h.self_of_nhds)
    exact hd
  · intro n
    have hd := he.eventually (hj.2.2.2.value.error n)
    exact hd
  have hr := (r.jets d w hb L hx ht hm 0).symm.value.error
  refine hr.congr ?_
  filter_upwards [(anchors l).eventually hz] with i hi
  exact sub_eq_self.mpr hi

end Replica

end Hilbert16.Insertion.Vertex.Centre

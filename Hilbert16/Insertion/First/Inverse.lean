module

public import Hilbert16.Insertion.First.Horizontal
public import Hilbert16.Insertion.First.Augment

@[expose] public section

/-! Invert the corrected square Jacobian before any replay
of the ordinary solves. Rows requiring an extra control can
be omitted from this estimate. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    {C : X.Centre F A m} {α : Type} {D : System α}
    {W : Workspace C.lower D} {c : W.slots.V × W.P} {p : ℕ → W.Inputs}
    {h : Tendsto p atTop (W.ranges c)} {T : C.Raised h}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : W.Inputs → E}
namespace Replica
variable (r : C.Replica h T f) (d : K.Differential) (w : K.WidthRules) (hb : Core X.box.ranges X.graph.state)
    {ι : Type*} {l : Filter ι} (L : Floor l)
    {x : ι → W.Inputs} {t : ι → ℝ} (hx : Tendsto x l (W.ranges c)) (ht : Tendsto t l (𝓝 A.t))

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (q : E →L[ℝ] Z)

def jacobian (n : ℕ) (z : (C.upper W).Inputs) := (C.upper W).original.prod (q.comp (fderiv ℝ (r.value n) z))

include d w hb hx ht in
theorem horizontal_lift (n : ℕ) (ha : Controls L (fun i => r.horizontalMatrix q n (t i) (x i))
    (fun _ => ContinuousLinearMap.id ℝ W.Inputs)) :
    Controls L (fun i => r.jacobian q n (C.raise W (x i,t i)))
      (fun _ => ContinuousLinearMap.id ℝ (C.upper W).Inputs) := by
  let R := C.raisedAxis h
  let y := fun i => C.raise W (x i,t i)
  have hy : Tendsto y l ((C.upper W).ranges c) := by
    have hv := R.put_limit
    rw [C.rest_ranges h,C.raised_time,C.raised_ranges] at hv
    exact (hv.comp (hx.prodMk ht)).congr' (.of_forall fun i => C.raised_put h _)
  let u := fun i => q.comp (fderiv ℝ (r.value n) (y i))
  let v := fun i => q.comp (r.horizontal n (t i) (x i))
  have hc := r.core d w hb n
  have hs (z : W.Inputs × ℝ) : (C.upper W).original (turnEquiv R z) = turnEquiv A (W.original z.1,z.2) :=
    Prod.ext (DFunLike.congr_fun (C.same_project W) z.1.1) rfl
  have hu : L.Moderate u := (Floor.moderate_const q).product (hc.slope.moderate hy)
    (.of_forall fun _ => ContinuousLinearMap.opNorm_comp_le _ _)
  have he : ∀ᶠ i in l, ∀ a, u i (turnEquiv R (a,0)) = v i a := by
    filter_upwards [hy.eventually hc.analytic] with i hi z
    have hp : R.plane (t i) (x i) = y i := C.raised_put h _
    rw [← hp] at hi
    have hj := (hi.differentiableAt.hasFDerivAt.comp (x i) (R.plane_deriv _ _)).fderiv
    rw [hp] at hj
    exact congrArg q (DFunLike.congr_fun hj.symm z)
  exact Controls.augment (turnEquiv R) (turnEquiv A) (C.upper W).original W.original hs u v hu he ha

include d w hb hx ht in
theorem inverse (hf : Core (W.ranges c) f) (M : ℝ)
    (hu : Controls L (fun i => W.original.prod (q.comp (fderiv ℝ f (x i))))
      (fun _ => ContinuousLinearMap.id ℝ W.Inputs)) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ n in atTop, ∀ y : ι → W.Inputs,
      (∀ᶠ i in l, ‖y i - x i‖ ≤ L.r i ^ k) →
      (∀ᶠ i in l, (W.original (y i)).1 = (W.original (x i)).1) →
      (∀ᶠ i in l, |pivot C.C (A.put (W.original (y i),t i))| ≤ M * L.r i) →
      Controls L (fun i => r.jacobian q n (C.raise W (y i,t i)))
        (fun _ => ContinuousLinearMap.id ℝ (C.upper W).Inputs) := by
  obtain ⟨k,hk,he⟩ := r.horizontal_control d w hb L hx ht q hf M hu
  refine ⟨k,hk,?_⟩
  filter_upwards [he] with n he y hy ho hm
  have hm' : ∀ᶠ i in l, y i ∈ W.region (x i) (L.r i^k) :=
    (hy.and ho).mono fun _ h => ⟨by rw [Metric.mem_closedBall,dist_eq_norm]; exact h.1,h.2⟩
  have ht' : Tendsto (fun i => L.r i ^ k) l (𝓝 0) := by
    simpa only [zero_pow hk.ne'] using L.zero.pow k
  exact r.horizontal_lift d w hb L (W.region_limit hx (squeeze_zero_norm' hy ht') ho) ht q n (he y hm' hm)

end Replica
end Hilbert16.Insertion.Vertex.Centre

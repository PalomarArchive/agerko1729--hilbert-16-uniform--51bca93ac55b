module

public import Hilbert16.Insertion.First.Matrix

@[expose] public section

/-! The same fixed depth works on the entire tail and
uniformly in the choice of corrected inputs. -/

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

def horizontalMatrix (n : ℕ) (t : ℝ) (z : W.Inputs) := W.original.prod (q.comp (r.horizontal n t z))

include d w hb hx ht in
theorem horizontal_control (hf : Core (W.ranges c) f) (M : ℝ)
    (hu : Controls L (fun i => W.original.prod (q.comp (fderiv ℝ f (x i))))
      (fun _ => ContinuousLinearMap.id ℝ W.Inputs)) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ n in atTop, ∀ y : ι → W.Inputs,
      (∀ᶠ i in l, y i ∈ W.region (x i) (L.r i^k)) →
      (∀ᶠ i in l, |pivot C.C (A.put (W.original (y i),t i))| ≤ M * L.r i) →
      Controls L (fun i => r.horizontalMatrix q n (t i) (y i)) (fun _ => ContinuousLinearMap.id ℝ W.Inputs) := by
  obtain ⟨k,hk,hc⟩ := hu.perturb
  obtain ⟨b,he⟩ := r.horizontal_error d w hb L hx ht hf M k hk
  refine ⟨k,hk,?_⟩
  filter_upwards [he] with n he y hy hm
  apply hc _ (‖q‖ * |b|)
  filter_upwards [he,hy,hm,L.pos] with i hi hy hm hp v
  let D₁ := fderiv ℝ f (x i)
  let D₂ := r.horizontal n (t i) (y i)
  have hz : ‖q (D₁ v) - q (D₂ v)‖ ≤ (‖q‖ * |b|) * L.r i ^ k * ‖v‖ := by
    rw [← map_sub,← sub_apply]
    calc
      _ ≤ ‖q‖ * ‖(D₁-D₂) v‖ := q.le_opNorm _
      _ ≤ ‖q‖ * (‖D₁-D₂‖ * ‖v‖) := mul_le_mul_of_nonneg_left ((D₁-D₂).le_opNorm _) (norm_nonneg _)
      _ ≤ ‖q‖ * ((|b| * L.r i ^ k) * ‖v‖) := by
        rw [norm_sub_rev]
        gcongr
        exact (hi _ hy hm).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
      _ = _ := by ring
  change ‖(W.original v,q (D₁ v))‖ ≤ ‖(W.original v,q (D₂ v))‖ + _
  rw [Prod.norm_def,Prod.norm_def]
  exact max_le ((le_max_left _ _).trans (le_add_of_nonneg_right (by positivity)))
    ((norm_le_norm_add_norm_sub' _ _).trans (add_le_add (le_max_right _ _) hz))

end Replica
end Hilbert16.Insertion.Vertex.Centre

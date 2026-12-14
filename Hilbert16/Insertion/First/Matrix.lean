module

public import Hilbert16.Insertion.First.Perturb
public import Hilbert16.Insertion.First.Region
public import Hilbert16.Insertion.ReplicaTube

@[expose] public section

/-! Compare the horizontal derivative of a restored system with
the original one uniformly on a shrinking ball of independent inputs. -/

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

include d w hb in
theorem core (n : ℕ) : Core ((C.upper W).ranges c) (r.value n) := by
  rw [← C.raised_ranges h]
  exact Core.of_coordinates fun a => (r.computed d w hb n a).core (C.inputs_core h d w hb)

def horizontal (n : ℕ) (t : ℝ) (y : W.Inputs) := fderiv ℝ (r.value n ∘ (C.raisedAxis h).plane t) y

include d w hb hx ht in
theorem horizontal_error (hf : Core (W.ranges c) f) (M : ℝ) (k : ℕ) (hk : 0 < k) :
    ∃ b : ℝ, ∀ᶠ n in atTop, ∀ᶠ i in l, ∀ y ∈ W.region (x i) (L.r i ^ k),
      |pivot C.C (A.put (W.original y,t i))| ≤ M * L.r i →
        ‖r.horizontal n (t i) y - fderiv ℝ f (x i)‖ ≤ b * L.r i ^ k := by
  let U := fun i => W.region (x i) (L.r i ^ k)
  let V := fun i => U i ∩ {y | |pivot C.C (A.put (W.original y,t i))| ≤ M * L.r i}
  have hv : over l V ≤ over l U := by
    intro s hs
    exact over_iff.mpr ((over_iff.mp hs).mono fun _ h _ hy => h _ hy.1)
  have hm : ∀ᶠ j in over l V, |pivot C.C (A.put (W.original j.2,t j.1))| ≤ M * (overFloor L V).r j :=
    over_iff.mpr (Eventually.of_forall fun _ _ h => h.2)
  have ha : Tendsto (fun i => L.r i ^ k) l (𝓝 0) := by
    simpa only [zero_pow hk.ne'] using L.zero.pow k
  have hs := W.region_reaches hx ha
  have he := (r.jets d w hb (overFloor L V) (hs.mono_left hv) (ht.comp (Reexpansion.base l V)) hm 1).symm
  obtain ⟨b,hb',hu⟩ := W.region_slope hx ha hf.diff.slope
  refine ⟨1+b,?_⟩
  filter_upwards [(at_depth (over l V)).mp (he.2.2.2.value.error k)] with n he
  filter_upwards [over_iff.mp he,hu] with i he hu y hy ht'
  rw [add_mul,one_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (fderiv ℝ f y) _).trans (add_le_add (he y ⟨hy,ht'⟩) ?_)
  exact (hu y hy).trans (mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact hy.1) hb')

end Replica
end Hilbert16.Insertion.Vertex.Centre

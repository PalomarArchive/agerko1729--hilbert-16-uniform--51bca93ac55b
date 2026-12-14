module

public import Hilbert16.Reexpansion.PendingInduction

@[expose] public section

/-!
# Assigning a width on a common monomial chart

The width may depend on every ordinary variable of the
chart. No comparison between its values on a slice and
its value at the hit is needed.
-/

noncomputable section
open Filter Function Topology
namespace Hilbert16.Reexpansion.External
open Elimination Box
variable {B : Box} {L : HitFloor} {k : ℕ} {F : B.Scalar}

structure Placement (T : Pending B F L k) (D : Chart) where
  σ : ℕ → ℕ
  inc : StrictMono σ
  map : D.box.X × D.box.Y → (T.D.X × ℝ) × T.D.Y
  hit : ∀ᶠ i in atTop, map (D.box.atHit i) = (external T.D T.H).atHit (σ i)
  fixed : ∀ᶠ t in D.box.slices, (map (D.box.slice t)).1.1 = T.D.x (σ t.1)
  ordinary : Tendsto (fun t => (map (D.box.slice t)).2) D.box.slices (𝓝 T.D.b)
  width_mono : D.Monomial (width T.D ∘ map)
  test_mono : T.test = 0 ∨ D.Monomial (T.test ∘ input T.D ∘ map)
  pos : ∀ᶠ t in D.box.slices, 0 < width T.D (map (D.box.slice t))

namespace Placement
variable {T : Pending B F L k} {D : Chart} (V : Placement T D)

def scale := width T.D ∘ V.map
def place := T.R.map ∘ V.map
def restore := input B ∘ V.place
def sample (q : ℕ × D.box.Y) := (V.σ q.1,(V.map (D.box.slice q)).2)

theorem sample_limit : Tendsto V.sample D.box.slices T.D.slices :=
  (V.inc.tendsto_atTop.comp tendsto_fst).prodMk V.ordinary

theorem scale_small : Tendsto (V.scale ∘ D.box.slice) D.box.slices (𝓝 0) := by
  apply slice_small V.width_mono
  refine (T.H.zero.comp V.inc.tendsto_atTop).congr' ?_
  exact V.hit.mono fun _ hi => congrArg (width T.D) hi.symm

def floor : Floor D.box.slices := ⟨V.scale ∘ D.box.slice,V.pos,V.scale_small⟩

theorem at_width : ∀ᶠ t in D.box.slices,
    V.map (D.box.slice t) = atWidth T.D (V.sample t) (V.floor.r t) :=
  V.fixed.mono fun _ h => Prod.ext (Prod.ext h rfl) rfl

theorem test_zero : Tendsto (fun t => T.test (T.D.slice (V.sample t)) / V.floor.r t ^ T.power)
    D.box.slices (𝓝 0) := by
  rcases V.test_mono with h | h
  · simp only [h,Pi.zero_apply,zero_div]
    exact tendsto_const_nhds
  have hm := (T.negligible.div (T.H.visible_r.pow T.power)).zero.comp V.inc.tendsto_atTop
  have hi : Tendsto (fun i => T.test (input T.D (V.map (D.box.atHit i))) / V.scale (D.box.atHit i)^T.power)
      atTop (𝓝 0) := by
    refine hm.congr' ?_
    filter_upwards [V.hit] with i hi
    exact congrArg (fun z => T.test (input T.D z) / width T.D z ^ T.power) hi.symm
  have ht := h.small_ratio V.width_mono T.power hi
  refine ht.congr' ?_
  filter_upwards [V.at_width] with q hq
  exact congrArg (fun z => T.test (input T.D z) / V.floor.r q ^ T.power) hq

theorem output : V.restore ∘ D.box.slice =ᶠ[D.box.slices]
    fun t => T.toPlan.value (V.sample t) (V.floor.r t) :=
  V.at_width.mono fun _ he => congrArg (input B ∘ T.R.map) he

theorem arrives : Tendsto (V.restore ∘ D.box.slice) D.box.slices B.ranges :=
  (T.toPlan.approach V.sample_limit V.scale_small).congr' V.output.symm

theorem old_free : ∀ᶠ t in D.box.slices, (V.restore (D.box.slice t)).1 = B.x (T.R.σ (V.σ t.1)) :=
  (V.output.trans (T.toPlan.onSlice V.sample_limit V.scale_small)).mono fun _ hi => congrArg Prod.fst hi

theorem estimate : Tendsto (fun t => F (V.restore (D.box.slice t)) / V.scale (D.box.slice t)^k)
    D.box.slices (𝓝 0) :=
  (T.estimate V.sample V.floor V.sample_limit V.test_zero).congr'
    (V.output.symm.mono fun t ht => congrArg (fun z => F z / V.floor.r t ^ k) ht)

end Placement
end Hilbert16.Reexpansion.External

module

public import Hilbert16.Insertion.First.Narrow
public import Hilbert16.Insertion.First.Comparison
public import Hilbert16.Insertion.ProgramScale

@[expose] public section

/-! A return to the original dimension with a recorded width
and a power bound on the inverse derivative. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion

namespace Vertex.Centre
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) (Y : Vertex K)

structure Finish (_C : X.Centre F A m) (Y : Vertex K) where
  σ : ℕ → ℕ
  inc : StrictMono σ
  map : Y.points → X.points
  first : Y.box.X →L[ℝ] X.box.X
  free : ∀ z, (map z).1 = first z.1
  rank_eq : rank Y.box = rank X.box
  width : Y.box.Scalar
  pos : ∀ z, 0 < width z
  small : Tendsto width Y.box.ranges (𝓝 0)
  joint : JointFactor Y.chart width
  roots : BoundedRoots Y.box.ranges width
  floor : HitFloor
  program : Program K X floor {F} Y {F ∘ map,width} σ map
  visible : (floor.pull inc.tendsto_atTop).Visible (width ∘ Y.box.atHit)
  controls : Controls (floor.pull inc.tendsto_atTop) (fderiv ℝ map ∘ Y.box.atHit)
    (fun _ => ContinuousLinearMap.id ℝ Y.points)

namespace Finish
variable {C Y} (T : C.Finish Y) {L : HitFloor}

structure Record (L : HitFloor) : Prop where
  program : Program K X L {F} Y {F ∘ T.map,T.width} T.σ T.map
  visible : (L.pull T.inc.tendsto_atTop).Visible (T.width ∘ Y.box.atHit)
  controls : Controls (L.pull T.inc.tendsto_atTop) (fderiv ℝ T.map ∘ Y.box.atHit)
    (fun _ => ContinuousLinearMap.id ℝ Y.points)

theorem record (h : L.Visible T.floor.r) : T.Record L :=
  ⟨T.program.transfer h,T.visible.transfer (h.pull T.inc.tendsto_atTop),T.controls.transfer (h.pull T.inc.tendsto_atTop)⟩

theorem hits : ∀ᶠ i in atTop, T.map (Y.box.atHit i) = X.box.atHit (T.σ i) := T.program.reads.hits

theorem goes : Tendsto T.map Y.box.ranges X.box.ranges := T.program.reads.goes

theorem smooth : ∀ᶠ z in Y.box.ranges, AnalyticAt ℝ T.map z := T.program.path.choose.smooth

theorem affine (d : K.Differential) (w : K.WidthRules) (a : K.Parameters) : AffineCore Y.box.ranges T.map :=
  .projection d w (T.program.pull w a) T.goes T.first T.free

theorem regular : ∀ᶠ i in atTop, Bijective (fderiv ℝ T.map (Y.box.atHit i)) := by
  filter_upwards [T.controls.injective] with i hi
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank T.rank_eq
    (f := (fderiv ℝ T.map (Y.box.atHit i)).toLinearMap)).mp hi⟩

theorem onto : Surjective T.first := by
  obtain ⟨i,hi,hj⟩ := (T.regular.and (Y.box.hits.eventually T.smooth)).exists
  let g := ContinuousLinearMap.fst ℝ X.box.X X.box.Y
  let f := T.first.comp (ContinuousLinearMap.fst ℝ Y.box.X Y.box.Y)
  have he : g ∘ T.map = f := funext T.free
  have hh := (g.hasFDerivAt.comp _ hj.differentiableAt.hasFDerivAt).fderiv
  rw [he,f.fderiv] at hh
  intro v
  obtain ⟨z,hz⟩ := hi.2 (v,0)
  exact ⟨z.1,(congrArg (fun M : Y.points →L[ℝ] X.box.X => M z) hh).trans (congrArg g hz)⟩

include T in
theorem dimension : Y.box.dim ≤ X.box.dim := by
  have ht := T.first.toLinearMap.finrank_le_finrank_of_surjective T.onto
  have h := T.rank_eq
  simp only [rank,Module.finrank_prod] at h
  change Module.finrank ℝ Y.box.Y ≤ Module.finrank ℝ X.box.Y
  omega

theorem unique : ∀ᶠ i in atTop, ∀ᶠ z in 𝓝 (Y.box.atHit i), T.map z = T.map (Y.box.atHit i) → z = Y.box.atHit i := by
  filter_upwards [T.regular,Y.box.hits.eventually T.smooth] with i hi hj
  let p := Y.box.atHit i
  let e := (LinearEquiv.ofBijective (fderiv ℝ T.map p).toLinearMap hi).toContinuousLinearEquiv
  have h : HasStrictFDerivAt T.map (e : Y.points →L[ℝ] X.points) p := hj.hasStrictFDerivAt
  filter_upwards [h.eventually_left_inverse] with z hz he
  rw [he,h.localInverse_apply_image] at hz
  exact hz.symm

end Finish
end Vertex.Centre
end Hilbert16.Insertion


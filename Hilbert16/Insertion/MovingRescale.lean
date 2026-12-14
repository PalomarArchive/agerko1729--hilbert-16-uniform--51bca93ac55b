module

public import Hilbert16.Insertion.MovingReference
public import Hilbert16.Insertion.Recursive

@[expose] public section

/-! A bounded rescaling can be certified by errors relative to the
width of each ordinary trial. Inverse estimates are needed on hits. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box
variable {B D : Chart} {F : B.Scalar} {A : B.box.Axis} {m : ℕ} (S : Site B F A m)
  {E : D.box.Axis} {R : Axis.Calibrated S.C D.box} {T : Axis.SectionWidth S.C E}

theorem GraphRules.WidthRules.slopes {K : GraphRules} (W : K.WidthRules) (h : K.Placed S) :
    BoundedSlope B.box.ranges F ∧ BoundedSlope B.box.ranges (pivot S.C) ∧
      BoundedSlope A.rest.ranges S.C.H := by
  obtain ⟨hh,hb⟩ := K.mass Conditioned.records S h
  refine ⟨?_,?_,W.slope hh hb⟩
  · cases h with
    | @intro α D B G hg F hf A m C H =>
      have ht := A.jets_limit (C.low 0 (by have := C.order; omega))
      apply W.slope (.intro G hg hf) (Box.bounded_of_limit (c := 0) ?_)
      exact ht.congr' (Eventually.of_forall fun p => by simp [Scales.jet])
  cases h with
  | @intro α D B G hg F hf A m C H =>
    exact W.slope (.intro G hg (K.jet G hg hf (m-1) A.dir))
      (Box.bounded_of_limit (A.root_contact C).base)

theorem moving_rescaling {P : Language}
    (hf : BoundedSlope B.box.ranges F) (hd : BoundedSlope B.box.ranges (pivot S.C))
    (hg : BoundedSlope A.rest.ranges S.C.H) (hr : R.Range) (h : T.Precision R) {c : ℝ} (hp : 0 < c)
    (hm : Tendsto (fun q => S.C.H (T.param q) / T.width q^(2*m.factorial)) (atTop ×ˢ 𝓝 E.b) (𝓝 c))
    (he : D.W.Differentiated R.field) (hn : P.normal D R.field)
    (ha : B.Compatible D hr.change) (hw : D.Monomial R.width)
    (hv : ∀ L : HitFloor, (L.pull R.inc.tendsto_atTop).Visible (D.values R.width) →
      P.records.holds B D hr.change L) :
    Nonempty (P.Rescaling S) := by
  have ht : Tendsto (fun i => (i,D.box.y i)) atTop D.box.slices := tendsto_id.prodMk D.box.hy
  have hu : Tendsto (D.values R.width) atTop (𝓝 0) := h.small.comp ht
  have hh : Tendsto (fun i => S.mass (R.σ i) / R.width (D.box.atHit i)^(2*m.factorial)) atTop (𝓝 c) := by
    refine ((h.mass hr hg hm).comp ht).congr' ?_
    filter_upwards [R.hit] with i hi
    change S.C.H (R.forward (D.box.atHit i)).1 / _ = _
    rw [hi]; rfl
  obtain ⟨j⟩ := h.reference hr hf hd
  have hb := h.bounded hr hf hd
  refine ⟨⟨D,R,hr,E,j,hb,he,hn,ha,?_,hw,hu,⟨c,hp,hh⟩,?_⟩⟩
  · intro L hL
    have hk : (L.pull R.inc.tendsto_atTop).Visible (fun i => R.width (D.box.atHit i)^(2*m.factorial)) := by
      refine (hL.pull R.inc.tendsto_atTop).factor (Floor.moderate_of_limit hh) ?_
      exact R.unit.mono fun _ hi => (div_mul_cancel₀ _ (pow_ne_zero _ hi.self_of_nhds)).symm
    exact hv L (hk.of_pow (by positivity) hu)
  intro L hL
  obtain ⟨g,_,hl⟩ := he.bounded hb
  have hk : (L.pull R.inc.tendsto_atTop).Visible (fun i => R.width (D.box.atHit i)^m) := by
    refine (hL.pull R.inc.tendsto_atTop).factor (Floor.moderate_of_limit (hl.values.comp D.box.hits)) ?_
    exact R.atHits.mono fun _ hi => hi.trans (mul_comm _ _)
  exact hv L (hk.of_pow (by have := S.C.order; omega) hu)

end Hilbert16.Insertion

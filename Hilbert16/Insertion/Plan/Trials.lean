module

public import Hilbert16.Insertion.Plan.Approach
public import Hilbert16.Insertion.Plan.Align
public import Hilbert16.Insertion.Plan.Correct

@[expose] public section

/-! Correct the aligned anchors, keeping the restored free and ordinary inputs exact. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    {C : X.Centre F A m} {B : Vertex K} {T : B.fields} {L : HitFloor}
    {v : View C.lower {C.C.H} B L T} {s : v.Surface} {t : C.Raised (input_goes v)}
    {r : Trials v s t} {σ : ℕ → ℕ}
    {b : RowSplit s.E} {n k : ℕ}
variable (r) (d : K.Differential) (w : K.WidthRules) (hb : Core X.box.ranges X.graph.state)
    (hr : s.Regular b) (hσ : StrictMono σ)
    (hm : Horizontal L (v.address ∘ B.box.atHit) (A.rest.atHit ∘ σ))
    (hw : ∀ᶠ i in atTop,|C.site.w (σ i)| = L.r i)
include d w hb hr hσ hm hw

theorem Trials.partial_active :
    ∃ y : ℕ × ℕ → v.W.Inputs,(lifts L).Negligible (fun i => y i - input v i.2) ∧
      (lifts L).Negligible (fun i => b.omitRow (r.value i.1 (C.raise v.W (y i,A.z (σ i.2))))) ∧
      ∀ᶠ i in depths (atTop : Filter ℕ),
        v.W.original (y i) = A.rest.atHit (σ i.2) ∧
        (C.upper v.W).original (C.raise v.W (y i,A.z (σ i.2))) = X.box.atHit (σ i.2) ∧
        b.keep (r.value i.1 (C.raise v.W (y i,A.z (σ i.2)))) = 0 := by
  have he (i) : A.put (A.rest.atHit i,A.z i) = X.box.atHit i := Prod.ext rfl (A.read_coords _)
  have ho := original_corrected hm
  have ht := A.z_limit.comp hσ.tendsto_atTop
  have hd := motion_corrected hm
  have hx := hd.goes (input_goes v)
  have hh : ∀ᶠ i in atTop, |pivot C.C (A.put (v.W.original (corrected v σ i),A.z (σ i)))| ≤ 1 * L.r i := by
    filter_upwards [ho,hw] with i ho hw
    rw [ho,he,read_pivot,one_mul]
    exact hw.le
  have hz : L.Negligible (s.F ∘ corrected v σ) := by
    refine (hd.move (input_goes v) s.core.slope).congr ?_
    filter_upwards [B.box.hits.eventually (s.zero.filter_mono B.box.ranges_le_nearby)] with i hi
    exact sub_eq_self.mpr hi
  have ha := r.approaches_small d w hb L hx ht hh hz
  obtain ⟨y,hy,hz,hj⟩ := hr.correct hd (anchors atTop) ha
  refine ⟨y,hy,(hz.linear b.omitRow).congr (.of_forall fun i => ?_),?_⟩
  · change _ = b.omitRow (r.value i.1 (C.raise v.W (y i,A.z (σ i.2))))
    rw [← C.raised_put (input_goes v)]; rfl
  filter_upwards [hj,(anchors atTop).eventually ho] with i hi ho
  have hu : v.W.original (y i) = A.rest.atHit (σ i.2) := hi.1.trans ho
  refine ⟨hu,?_,?_⟩
  · rw [C.raise_original,hu,he]
  rw [← C.raised_put (input_goes v)]
  exact hi.2

end Hilbert16.Insertion.Vertex.Centre

module

public import Hilbert16.Insertion.Plan.Trials
public import Hilbert16.Insertion.First.Trials

@[expose] public section

/-! Partial placements fix the exact rows and retain a high-order residual in the other rows. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    {C : X.Centre F A m} {B : Vertex K} {T : B.fields} {L : HitFloor}
    {v : View C.lower {C.C.H} B L T} {s : v.Surface} {t : C.Raised (input_goes v)}
    {r : Trials v s t} {σ : ℕ → ℕ}
    {b : RowSplit s.E} {n k : ℕ}

structure Partial (r : Trials v s t) (b : RowSplit s.E) (hσ : StrictMono σ) (n k : ℕ) where
  p : ℕ → v.W.Inputs
  active : (C.upper v.W).Active v.c σ hσ (fun i => C.raise v.W (p i,A.z (σ i)))
  original : ∀ᶠ i in atTop,v.W.original (p i) = A.rest.atHit (σ i)
  location : ∀ᶠ i in atTop,‖p i - input v i‖ ≤ L.r i^k
  zero : ∀ᶠ i in atTop,b.keep (r.value n (C.raise v.W (p i,A.z (σ i)))) = 0
  residual : ∀ᶠ i in atTop,‖b.omitRow (r.value n (C.raise v.W (p i,A.z (σ i))))‖ ≤ L.r i^(k+1)
  small : ∃ e : ℝ, ∀ᶠ i in atTop,
    ‖(C.upper v.W).physical (C.raise v.W (p i,A.z (σ i))) - v.W.physical (input v i)‖ ≤ e * L.r i
  free : ∀ᶠ i in atTop,v.W.project (p i).1 = v.W.project (input v i).1
  width : ∀ᶠ i in atTop,|C.site.w (σ i)| = L.r i
  control : Controls L (fun i => r.jacobian b.keep n (C.raise v.W (p i,A.z (σ i))))
    (fun _ => ContinuousLinearMap.id ℝ _)

variable (r) (d : K.Differential) (w : K.WidthRules) (a : K.Parameters) (hb : Core X.box.ranges X.graph.state)
    (hr : s.Regular b) (hσ : StrictMono σ)
    (hm : Horizontal L (v.address ∘ B.box.atHit) (A.rest.atHit ∘ σ))
    (hw : ∀ᶠ i in atTop,|C.site.w (σ i)| = L.r i)
include d w a hb hr hσ hm hw

set_option maxHeartbeats 800000 in
theorem Trials.partial_place (k : ℕ) : ∀ᶠ n in atTop,Nonempty (Partial r b hσ n k) := by
  have hw' : ∀ᶠ i in atTop,|C.site.w (σ i)| ≤ 1 * L.r i := hw.mono fun _ h => h.le.trans_eq (one_mul _).symm
  obtain ⟨e,_,hc⟩ := r.control b d w tendsto_id L.visible_r hb hr hσ.tendsto_atTop hm.free hw'
  obtain ⟨y,hy,hz,hj⟩ := r.partial_active d w hb hr hσ hm hw
  have hx := (motion_corrected hm).symm.error
  have hd : (lifts L).Negligible (fun i => y i - corrected v σ i.2) :=
    (hy.add (hx.pull (anchors atTop))).congr (.of_forall fun _ => sub_add_sub_cancel ..)
  filter_upwards [hc,(at_depth atTop).mp hj,(at_depth atTop).mp (hy k),(at_depth atTop).mp (hz (k+1)),
    (at_depth atTop).mp (hd 1),(at_depth atTop).mp (hy e)] with n hc hj hk hz hd hy
  let p := fun i => y (n,i)
  have hd' : ∀ᶠ i in atTop, ‖p i - corrected v σ i‖ ≤ L.r i := hd.mono fun _ h => h.trans_eq (pow_one _)
  have he := hj.mono fun _ h => h.1
  have ht := hj.mono fun _ h => h.2.1
  have hgo := C.raise_to v.W hσ.tendsto_atTop ((motion_corrected hm).goes (input_goes v))
      he (squeeze_zero_norm' hd' L.zero) ht
  obtain ⟨V⟩ := (C.upper v.W).activate hσ w a hgo ht
  refine ⟨p,V,he,hk,hj.mono fun _ h => h.2.2,hz,?_,?_,hw,hc p hy he⟩
  · obtain ⟨b,hb⟩ := C.physical_move v.W hσ.tendsto_atTop d w hw' (original_corrected hm) ht hd'
    refine ⟨b+1,?_⟩
    filter_upwards [hb,physical_corrected hm w 1] with i hi hh
    rw [add_mul,one_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hi (hh.trans_eq (pow_one _)))
  exact (he.and hm.free).mono fun _ h => (congrArg Prod.fst h.1).trans h.2.symm

end Hilbert16.Insertion.Vertex.Centre

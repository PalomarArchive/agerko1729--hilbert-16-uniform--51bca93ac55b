module

public import Hilbert16.Elimination.Slice
public import Hilbert16.Elimination.Descent

@[expose] public section

/-!
# From signed expansions to the exact descent

The independent ordinary derivatives are requested after the
map and the scalar field have been fixed. Each request may
subtract an ordinary analytic germ before taking a leading term.
-/

noncomputable section
open Filter Set Topology
namespace Hilbert16.Elimination
open Box

namespace Scales
variable {B : Box} {n : ℕ} {W : Scales B n} {F : B.Scalar}

structure Differentiated (W : Scales B n) (F : B.Scalar) : Prop where
  analytic : ∀ᶠ q in B.ranges, AnalyticAt ℝ F q
  derivative : ∀ (g : B.Y → ℝ), AnalyticAt ℝ g B.b →
    ∀ k v, W.Asymptotic (residual F g k v)

theorem Differentiated.asymptotic (h : W.Differentiated F) : W.Asymptotic F := by
  simpa only [residual_zero,sub_zero] using h.derivative (fun _ => 0) analyticAt_const 0 0

theorem Differentiated.limits (h : W.Differentiated F) {g : B.Y → ℝ} (hg : AnalyticAt ℝ g B.b)
    (ht : B.Converges F g) : B.Limits F g :=
  limits_of_targets h.analytic hg ht.targets fun k v => (h.derivative g hg k v).resolved

theorem Differentiated.bounded (h : W.Differentiated F) (hb : B.BoundedValues F) :
    ∃ g, B.Converges F g ∧ B.Limits F g := by
  obtain ⟨g,hg,ht⟩ := h.asymptotic.bounded hb
  exact ⟨g,ht,h.limits hg ht⟩

end Scales

variable {N : (D : Box) → D.Scalar → Prop} {B D : Box} {F : B.Scalar} {n : ℕ}

theorem normalizes_of_first {σ : ℕ → ℕ} {hs : StrictMono σ} {W : Scales (B.sub σ hs) n}
    (H : W.First F) (hn : N (B.sub σ hs) (W.normalize H.order F))
    (hd : W.Differentiated (W.normalize H.order F)) : Normalizes N B F :=
  ⟨σ,hs,Or.inr ⟨_,_,hn,W.same _ _,hd.limits H.analytic H.limit,H.nonzero⟩⟩

theorem normalizes_of_identity {σ : ℕ → ℕ} {hs : StrictMono σ}
    (h : (B.sub σ hs).Identical F) : Normalizes N B F :=
  ⟨σ,hs,Or.inl h⟩

variable {A : B.Axis} {m : ℕ} {C : A.Contacts F m}

theorem rescales_of_slice (hd : D.dim ≤ B.dim) {E : D.Axis} {R : Axis.Calibrated C D}
    {T : Axis.SectionWidth C E} (ha : T.Accurate R) {W : Scales D n}
    (h : W.Differentiated R.field) (hn : N D R.field) : Rescales N C := by
  obtain ⟨g,ht,hl⟩ := h.bounded ha.bounded
  exact ⟨D,E,R.field,g,hd,hn,⟨R.lift⟩,hl,⟨ha.reference.comparison ht⟩⟩

/-- Criteria on a forward map that initially misses the anchors.
The comparison and expansion conditions may be verified uniformly
over all corrections within the Newton estimate. -/
theorem rescales_of_approximate (R : Axis.Approximate C D) (hd : D.dim ≤ B.dim)
    (h : ∀ (H : Correction D) (hc : R.Calibrates H),
      ∃ (E : H.box.Axis) (T : Axis.SectionWidth C E) (n : ℕ) (W : Scales H.box n),
        T.Accurate (R.lift hc) ∧ W.Differentiated (R.lift hc).field ∧ N H.box (R.lift hc).field) :
    Rescales N C := by
  obtain ⟨H,hc⟩ := R.correct
  obtain ⟨E,T,n,W,ha,hw,hn⟩ := h H hc
  exact rescales_of_slice (D := H.box) hd ha hw hn

end Hilbert16.Elimination

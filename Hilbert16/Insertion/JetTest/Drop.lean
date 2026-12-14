module

public import Hilbert16.Insertion.JetTest.Compared
public import Hilbert16.Insertion.JetTest.Remainder

@[expose] public section

/-! Multiplicity drop by mixed-jet comparison at the hits. The
comparison on a whole line uses only the original chart. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.JetTest
open Elimination Box
variable {B : Box} {A : B.Axis} {F : B.Scalar} {m : ℕ} {C : A.Contacts F m}
    {D : Chart} {E : D.box.Axis} {K : GraphRules} {R : Axis.Calibrated C D.box}

def mass (R : Axis.Calibrated C D.box) (i : ℕ) := C.H (param R i) / scale R i ^ (2*m.factorial)

namespace Compared
variable (h : Compared R) (s : K.Signed D R.field)
include h s

theorem bounded : D.box.BoundedValues R.field :=
  s.bounded_of_jets (h.bound (D.box.hits.eventually s.differentiated.analytic))

theorem stable {v : ℝ} (hv : v≠0) (hu : Tendsto (D.values (JetTest.argument R)) atTop (𝓝 v))
    (hm : Tendsto (mass R) atTop (𝓝 0)) : D.box.Stable R.field := by
  have ht : Tendsto (R.forward ∘ D.box.atHit) atTop (A.rest.ranges ×ˢ 𝓝 0) :=
    ((A.rest.hits.prodMk (A.w_limit C)).comp R.inc.tendsto_atTop).congr' (R.hit.mono fun _ h => h.symm)
  let T := C.along (large R) (C.chart.limit.comp ht)
  have he : Tendsto (fun i => T.w i / scale R i) atTop (𝓝 v) := by
    refine hu.congr' ?_
    filter_upwards [ht.eventually C.chart.large] with i hi
    exact congrArg (· / scale R i) (C.chart.apply_restore hi).symm
  have hc : Tendsto (D.values R.field) atTop (𝓝 (T.principal v)) := T.dominant he hm
  have hh := s.limit_of_jets (h.bound (D.box.hits.eventually s.differentiated.analytic)) hc
  exact ⟨_,T.principal_nonzero hv,hh.comp (D.box.slice_limit _)⟩

theorem smaller (hk : Core B.ranges (pivot C)) (hf : Core B.ranges F)
    (hi : ∀ j≤m,Independent E (divided R j)) (hu : Transverse E (JetTest.argument R))
    (hr : Tendsto (scale R) atTop (𝓝 0)) {a b : ℝ} (ha : 0 < a)
    (hm : ∀ᶠ i in atTop,a ≤ mass R i ∧ mass R i ≤ b) :
    ∃ g k,k<m ∧ D.box.Limits R.field g ∧ E.Order g k := by
  have hx := D.box.hits.eventually s.differentiated.analytic
  obtain ⟨g,_,hg⟩ := s.limits_of_jets (h.bound hx)
  obtain ⟨φ,c,hφ,hc⟩ := h.subseq
  have ht := hφ.tendsto_atTop
  have hv (v : ℝ) : Tendsto (fun i => C.divided (param R (φ i)) (scale R (φ i)) v) atTop (𝓝 (table m c v)) := by
    have hw : Tendsto (fun i => table m (fun j => divided R j (D.box.atHit (φ i))) v) atTop (𝓝 (table m c v)) :=
      tendsto_finsetSum _ (fun j hj => ((hc j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).mul_const (v^j)).div_const _)
    simpa only [comp_apply,sub_add_cancel,zero_add] using ((remainder R hk hf hr v).comp ht).add hw
  have ho := C.product_drop (u:=E.t) ((large R).comp ht) (hr.comp ht) ha (ht.eventually hm) (.of_forall hv)
  have hp : Pure E (map φ atTop) R.field (table m c) :=
    h.pure ht hx hi hu (fun j hj => tendsto_map'_iff.mpr (hc j hj))
  obtain ⟨k,hk,he⟩ := hp.order ht hg ho
  exact ⟨g,k,hk,hg,he⟩

end Compared
end Hilbert16.Insertion.JetTest


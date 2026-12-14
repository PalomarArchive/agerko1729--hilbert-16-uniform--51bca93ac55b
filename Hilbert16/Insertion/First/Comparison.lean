module

public import Hilbert16.Insertion.First.Transport

@[expose] public section

/-! Convert mixed derivative comparison into the original
whole-line comparison. The analytic profile is determined by
all of its pure jets at the limiting anchor. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion

namespace JetTest

variable {B : Box} {A : B.Axis} {F : B.Scalar} {m : ℕ} {C : A.Contacts F m}
    {D : Chart} {E : D.box.Axis} {K : GraphRules} {R : Axis.Calibrated C D.box}

theorem Pure.agrees {l : Filter ℕ} [l.NeBot] {u : D.box.Scalar} {p : ℝ → ℝ}
    {g : D.box.Y → ℝ} (h : Pure E l u p) (hl : l ≤ atTop) (hg : D.box.Limits u g) :
    E.profile g =ᶠ[𝓝 E.t] p := by
  have ha := E.analytic_profile hg.ordinary
  have he (k : ℕ) : iteratedDeriv k (E.profile g - p) E.t = 0 := by
    have hh := tendsto_nhds_unique ((hg.sample k E.dir).mono_left hl) (h.sample k)
    rw [← E.read_coords D.box.b,Axis.dir,E.axial_vertical] at hh
    rw [iteratedDeriv_sub ha.contDiffAt h.analytic.contDiffAt,sub_eq_zero]
    exact hh
  have ht : analyticOrderAt (E.profile g - p) E.t = ⊤ := by
    by_contra h'
    obtain ⟨k,hk⟩ := ENat.ne_top_iff_exists.mp h'
    exact ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (ha.sub h.analytic)).mp hk.symm).2 (he k)
  exact (analyticOrderAt_eq_top.mp ht).mono fun _ hz => sub_eq_zero.mp hz

theorem Compared.reference (h : Compared R) (s : K.Signed D R.field)
    (hk : Core B.ranges (pivot C)) (hf : Core B.ranges F)
    (hi : ∀ j ≤ m, Independent E (divided R j)) (hu : Transverse E (JetTest.argument R))
    (hr : Tendsto (scale R) atTop (𝓝 0)) {a b : ℝ} (ha : 0 < a)
    (hm : ∀ᶠ i in atTop, a ≤ mass R i ∧ mass R i ≤ b)
    {g : D.box.Y → ℝ} (hg : D.box.Converges R.field g) :
    Nonempty (Axis.Comparison C E R.field g) := by
  have hx := D.box.hits.eventually s.differentiated.analytic
  obtain ⟨G,hG,hl⟩ := s.limits_of_jets (h.bound hx)
  obtain ⟨φ,c,hφ,hc⟩ := h.subseq
  have ht := hφ.tendsto_atTop
  have hv (v : ℝ) : Tendsto (fun i => C.divided (param R (φ i)) (scale R (φ i)) v) atTop (𝓝 (table m c v)) := by
    have hw : Tendsto (fun i => table m (fun j => divided R j (D.box.atHit (φ i))) v) atTop (𝓝 (table m c v)) :=
      tendsto_finsetSum _ (fun j hj => ((hc j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).mul_const (v^j)).div_const _)
    simpa only [comp_apply,sub_add_cancel,zero_add] using ((remainder R hk hf hr v).comp ht).add hw
  have hp : Pure E (map φ atTop) R.field (table m c) :=
    h.pure ht hx hi hu (fun j hj => tendsto_map'_iff.mpr (hc j hj))
  refine ⟨param R ∘ φ,scale R ∘ φ,a,b,ha,(large R).comp ht,hr.comp ht,ht.eventually hm,hg.line E,?_⟩
  filter_upwards [hG.line E,hp.agrees ht hl] with v hv' he
  rw [he] at hv'
  simpa only [comp_apply,sub_self] using hv'.sub (hv v)

theorem Regular.reference {U : ℕ → ℝ} (h : Regular R U) (s : K.Signed D R.field)
    (hk : Core B.ranges (pivot C)) (hf : Core B.ranges F)
    (hi : ∀ j ≤ m, Fixed {E} (absolute R j)) (hu : Transverse E (JetTest.argument R))
    {a b : ℝ} (ha : 0 < a) (hm : ∀ᶠ i in atTop, a ≤ mass R i ∧ mass R i ≤ b)
    {g : D.box.Y → ℝ} (hg : D.box.Converges R.field g) :
    Nonempty (Axis.Comparison C E R.field g) :=
  (h.comparison hk hf (fun j hj => (hi j hj).toControlled) hu.ordinary.controlled).reference s hk hf
    (fun _ hj => (h.fixed hk hf hi hj).independent E (by simp)) hu h.small ha hm hg

end JetTest
end Hilbert16.Insertion

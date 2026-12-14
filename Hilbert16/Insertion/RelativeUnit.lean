module

public import Hilbert16.Insertion.Adjusted
public import Hilbert16.Insertion.WidthShift

@[expose] public section

/-! An error small to positive order in all derivatives is small
on the full chart when it is a member of the signed algebra. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]

variable {K : GraphRules} {Y : Vertex K} {N : HitFloor} {f g : Y.box.Scalar}

theorem chart_error (hf : K.Signed Y.chart f) (he : JetTest.Rates atTop (clock N) Y.box.atHit 1 f) :
    Tendsto f Y.box.ranges (𝓝 0) := by
  have h := jet_decay (time N) zero_lt_one he
  have hb : Y.box.JetBound f := fun k v => ⟨_,(h k v).norm.eventually (eventually_le_nhds (lt_add_one _))⟩
  exact hf.limit_of_jets hb (rate_zero (he 0) (time N) zero_lt_one)

theorem relative_divisor (d : K.Differential) (hf : f ∈ K.algebra Y.chart) (hg : g ∈ K.algebra Y.chart)
    (hd : Divisor Y.chart N f) (he : JetTest.Rates atTop (clock N) Y.box.atHit 1 (g/f - 1)) : Divisor Y.chart N g := by
  have hh := (d.inverse (.intro Y.graph Y.good hf) hd.monomial).mem
  have hk : g/f - 1 ∈ K.algebra Y.chart := by
    rw [div_eq_mul_inv]
    exact (K.algebra Y.chart).sub_mem ((K.algebra Y.chart).mul_mem hg hh) (K.algebra Y.chart).one_mem
  have h := (chart_error (.intro Y.graph Y.good hk) he).add_const 1
  have h' : Tendsto (g/f) Y.box.ranges (𝓝 1) := by
    simpa only [Pi.sub_apply,Pi.one_apply,sub_add_cancel,zero_add] using h
  have hu := ((JointFactor.of_limit (D := Y.chart) one_ne_zero h').mul hd.joint).congr
    ((hd.nonzero.filter_mono Y.box.ranges_le_nearby).mono fun z hz => div_mul_cancel₀ (g z) hz)
  exact Divisor.of_signed (.intro Y.graph Y.good hg) hu.monomial (hd.visible.of_ratio (h'.comp Y.box.hits) one_ne_zero)

theorem BoundedRoots.dampens {l : Filter V} {u : V → ℝ} (h : BoundedRoots l u)
    {x : ℕ → V} (hx : Tendsto x atTop l) (N : HitFloor) (k : ℕ) : Dampens atTop (clock N) x k u := by
  intro n hn
  obtain ⟨v,he,hv⟩ := h n hn
  exact ⟨v,he,hv.rate hx (time N)⟩

variable {α : Type} {D : System α} (W : Workspace Y D) (hb : Core Y.box.ranges Y.graph.state)
include hb in
theorem Workspace.factor_roots (c) {a : Exponent (D.n+1)} (ha : 0 ≤ a) : BoundedRoots (W.ranges c) (W.factor a) := by
  rcases ha.eq_or_lt with rfl|ha
  · intro k _; exact ⟨1,by ext; simp [Workspace.factor],Core.const 1⟩
  intro n hn
  obtain ⟨v,he,hv⟩ := (D.weight_roots ha).boundedRoots (W.base c) n hn
  exact ⟨_,congrArg (· ∘ W.physical) he,W.along hb c hv⟩

end Hilbert16.Insertion

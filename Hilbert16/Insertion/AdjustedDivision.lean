module

public import Hilbert16.Insertion.CompareUnit

@[expose] public section

/-! After the scalar solves, compare weighted outputs directly
with their original representatives on the ideal graph. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) {α : Type} {D : System α}

open Reexpansion
variable {W : Workspace C.lower D} {c : W.slots.V × W.P} {p : ℕ → W.Inputs}
    {h : Tendsto p atTop (W.ranges c)} {T : C.Raised h}
    {Y : Vertex K} {M : W.Setup Y} {N : HitFloor}
    {y : Y.points → (C.upper W).Inputs} {z : ℕ → W.Inputs} {b : ℝ}

namespace Adjusted
variable {C} (j : C.Adjusted h T M N y z b)
  (d : K.Differential) (w : K.WidthRules) (hb : Core X.box.ranges X.graph.state)
  {ξ : ℕ → Y.points} (hξ : M.project ∘ ξ = z)
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Y.points → E} {U : Y.fields} {a : ℝ}

  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {u : Insertion.X D.f × V → W.Ord} {x : ℕ → Insertion.X D.f × V}
  (R : M.Execution N ξ G U u x a)
  (hm : M.project ∘ ξ =ᶠ[atTop] W.trace u ∘ x)
  (hab : a ≤ b) {n : ℕ} (hn : b ≤ n) {e : Exponent (D.n+1)} (he : 0 ≤ e)
  {q : ℕ} (hp : IntervalPower N q (W.factor e ∘ z)) (hq : (q:ℝ) < a)
include j d w hb hξ hm hab hn he hp hq

theorem division {f : W.Inputs → ℝ} (hf : Core (W.ranges c) f) (k : ℕ)
    (hs : JetRate atTop (clock N) (R.Q.shadow x ξ) 0 k 0 ((f/W.factor e) ∘ M.project ∘ R.Q.ref u)) :
    ∃ r > 0, Implicit.Jets atTop (clock N) r (R.Q.shadow x ξ) R.Q.Z.box.atHit k
      ((f/W.factor e) ∘ M.project ∘ R.Q.ref u) ((f ∘ M.project ∘ R.Q.forward)/(j.raw e ∘ R.Q.forward)) := by
  have hpos := ((Nat.cast_nonneg q).trans_lt hq).trans_le hab
  have hn' : 0 < n := Nat.cast_pos.mp (hpos.trans_le hn)
  obtain ⟨hw,hv⟩ := j.weight_jets d w hb hξ hpos he hn
  have hh : IntervalPower N q ((W.factor e ∘ M.project ∘ R.Q.ref u) ∘ R.Q.shadow x ξ) := by
    filter_upwards [hp,R.Q.aligned u x ξ hm] with i hi ht
    have hg : M.project (R.Q.ref u (R.Q.shadow x ξ i)) = z i := (congrArg M.project ht).trans (congrFun hξ i)
    simpa only [comp_apply,hg] using hi
  have hd := R.pull le_rfl (jets_weaken (j.move hξ hpos hf k) hab)
  have ht := normalized_jets hq hh (R.dampens ((Nat.cast_nonneg _).trans hq.le) (hw k)) hs hd
    (R.pull le_rfl (jets_weaken (hv k) hab))
  let r := min 1 (a-q)
  have hr : 0 < r := lt_min zero_lt_one (sub_pos.mpr hq)
  have h₁ : r ≤ a := (min_le_right ..).trans (sub_le_self _ (Nat.cast_nonneg q))
  have hj := j.relative d w hb he hp.visible hn'
  have hu (k) : Implicit.Jets atTop (clock N) r (R.Q.shadow x ξ) R.Q.Z.box.atHit k
      (fun _ => (1:ℝ)) ((j.built e n ∘ R.Q.forward)/(j.raw e ∘ R.Q.forward)) :=
    R.pull h₁ (jets_weaken (compare_unit (time N) (x := ξ) hj k) (min_le_left ..))
  exact ⟨r,hr,switch_divisor (time N) hr hu (jets_weaken ht (min_le_right ..))⟩

end Adjusted

end Hilbert16.Insertion.Vertex.Centre

module

public import Hilbert16.Insertion.Plan.Gap
public import Hilbert16.Insertion.First.Smooth

@[expose] public section

/-! Dividing by a transverse power spends at most the original multiplicity in clock rate. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    {C : X.Centre F A m} {B : Vertex K} {T : B.fields} {L : HitFloor}
    {v : View C.lower {C.C.H} B L T} {s : v.Surface} {t : C.Raised (input_goes v)}
    {r : Trials v s t} {σ : ℕ → ℕ} {hσ : StrictMono σ}
    {b : RowSplit s.E} {n k : ℕ}
namespace Partial.Augment
variable {P : Partial r b hσ n k} (E : P.Augment)
  (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
  (hb : Core X.box.ranges X.graph.state) (hu : v.Widths)

namespace Replay
variable {E} {c : ℝ} (R : E.Replay c) (hc : 0 < c)
  (hv : ∀ f ∈ K.algebra C.lower.chart,f ∘ v.address ∈ K.algebra B.chart)
  (hm : Suppressed B.chart L (C.C.H ∘ v.address)) {j : ℕ}

variable (D : C.Finish R.Z) (hD : D.map = E.projection R.Q)
    (hS : D.width = E.finalSize R.Q)

include hD in
theorem coefficient (j : ℕ) : D.absCoeff j = R.post j * D.width⁻¹^(m-j) := by
  funext x
  change C.C.coeff (A.unpack (D.map x)).1 j / D.width x^(m-j) = _ * (D.width x)⁻¹^(m-j)
  rw [hD,E.background,div_eq_mul_inv,inv_pow]; rfl

include hS in
theorem sharp_size : Sharp atTop (clock E.N) 1 (D.width ∘ R.Z.box.atHit) := by
  have he : D.width ∘ R.Z.box.atHit =ᶠ[atTop] E.N.r := by
    rw [hS]; exact E.finalWidth R.Q R.run.path
  have h := Floor.sharp_clock E.N
  exact ⟨.of_forall fun _ => (D.pos _).ne',h.rate.congr he.symm,h.inverse.congr (he.symm.fun_comp Inv.inv)⟩

include hD hS d w hc hv hm in
theorem normalized (hj : j < m) (l : ℕ) :
    JetRate atTop (clock E.N) R.Z.box.atHit 0 l (c - m) (D.absCoeff j) := by
  rw [R.coefficient D hD]
  have ht := time E.N
  have hw := (D.roots.rates R.Z.box.hits ht (R.sharp_size D hS)).2 l
  have hp := R.low_rate d w hc hv hm hj l
  have he := hp.bilin (Reexpansion.power ht hw (m-j)) ht (ContinuousLinearMap.mul ℝ ℝ)
  refine he.weaken ?_
  have hh : ((m-j:ℕ):ℝ) ≤ m := Nat.cast_le.mpr (Nat.sub_le m j)
  linarith

include hD hS d w hv hm in
theorem controlled (hq : (m:ℝ) < c) (j : ℕ) (hj : j ≤ m) :
    JetTest.Controlled R.Z.box (D.absCoeff j) := by
  have hc := (Nat.cast_nonneg (α:=ℝ) m).trans_lt hq
  have hs := D.smooth_absolute j
  rcases hj.eq_or_lt with rfl|hj
  · rw [R.coefficient D hD,tsub_self,pow_zero,mul_one] at hs ⊢
    exact R.top_controlled d w hc hv hs
  exact JetTest.Controlled.null hs (jet_decay (time E.N) (sub_pos.mpr hq) (R.normalized d w hc hv hm D hD hS hj))

include hD hS d w hv hm in
theorem mass_zero (hq : (m:ℝ) < c) : Tendsto D.mass atTop (𝓝 0) := by
  refine D.zero_mass fun j hj => ?_
  have hc := (Nat.cast_nonneg (α:=ℝ) m).trans_lt hq
  exact rate_zero (R.normalized d w hc hv hm D hD hS (j:=j) (by omega) 0).value (time E.N) (sub_pos.mpr hq)

end Replay
end Partial.Augment
end Hilbert16.Insertion.Vertex.Centre

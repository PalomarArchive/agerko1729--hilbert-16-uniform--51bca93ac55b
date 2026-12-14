module

public import Hilbert16.Insertion.AdjustedDivision
public import Hilbert16.Insertion.First.Match

@[expose] public section

/-! Every absolute Taylor coefficient retains the ordinary
profile from the lower graph after division by the active
monomial to the appropriate power. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) {α : Type} {D : System α}

open Reexpansion
variable {B : Vertex K} {L : HitFloor} {S : B.fields} {v : View C.lower {C.C.H} B L S}
    {T : C.Raised (input_goes v)} {Y : Vertex K} {M : v.W.Setup Y} {N : HitFloor}
    {y : Y.points → (C.upper v.W).Inputs} {x : ℕ → B.points} {z : ℕ → v.W.Inputs} {b : ℝ}

theorem absolute_core (d : K.Differential) (w : K.WidthRules) (l : ℕ) (hl : l ≤ m) :
    Core A.rest.ranges (fun p => C.C.coeff p l) := by
  apply d.core w (C.signed_coeff l)
  rcases hl.eq_or_lt with rfl|hl
  · exact bounded_of_limit (C.C.top.comp (tendsto_id.prodMk C.C.base_limit))
  exact bounded_of_limit (C.C.coeff_limit hl)

namespace Adjusted
variable {C} (j : C.Adjusted (input_goes v) T M N y z b)
  (d : K.Differential) (w : K.WidthRules) (hb : Core X.box.ranges X.graph.state)
  {ξ : ℕ → Y.points} (hξ : M.project ∘ ξ = z)
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Y.points → E} {U : Y.fields} {a : ℝ}
  (R : M.Execution N ξ G U v.states (B.native ∘ x) a)
  (hx : Tendsto x atTop B.box.ranges)
  (hm : M.project ∘ ξ =ᶠ[atTop] v.W.trace v.states ∘ B.native ∘ x)
  (hab : a ≤ b) {n : ℕ} (hn : b ≤ n) {e : Exponent (B.system.n+1)} (he : 0 ≤ e)
  {q : ℕ} (hp : IntervalPower N q (v.W.factor e ∘ z)) (hq : ((q*m:ℕ):ℝ) < a)
include j d w hb hξ hx hm hab hn he hp hq

theorem coefficients (l : ℕ) (hl : l ≤ m) (hs : Core B.box.ranges (C.oldCoefficient v.W e l ∘ v.p)) (k : ℕ) :
    ∃ r > 0, Implicit.Jets atTop (clock N) r (R.Q.shadow (B.native ∘ x) ξ) R.Q.Z.box.atHit k
      (C.oldCoefficient v.W e l ∘ M.project ∘ R.Q.ref v.states)
      (fun u => C.C.coeff (v.W.original (M.project (R.Q.forward u))) l /
        ((C.upper v.W).factor e ∘ y ∘ R.Q.forward) u ^ (m-l)) := by
  let t := m-l
  let f := (fun u => C.C.coeff u l) ∘ v.W.original
  have hf : Core (v.W.ranges v.c) f := (C.absolute_core d w l hl).pre v.W.original (v.W.goes _)
  have hu : v.W.factor (t • e) = v.W.factor e ^ t := by
    unfold Workspace.factor; rw [Scales.monomial_nat]; rfl
  have hv : j.raw (t • e) = j.raw e ^ t := by
    unfold raw Workspace.factor; rw [Scales.monomial_nat]; rfl
  have hl' : IntervalPower N (q*t) (v.W.factor (t • e) ∘ z) := by rw [hu]; exact hp.pow _
  have hq' : ((q*t:ℕ):ℝ) < a :=
    (Nat.cast_le.mpr (Nat.mul_le_mul_left q (Nat.sub_le m l))).trans_lt hq
  have ht := hx.congr' (R.Q.old_eq hm).symm
  have hu' := hs.pre R.Q.old (tendsto_map'_iff.mpr ht)
  have hc : JetRate atTop (clock N) (R.Q.shadow (B.native ∘ x) ξ) 0 k 0
      ((f / v.W.factor (t • e)) ∘ M.project ∘ R.Q.ref v.states) := by
    rw [hu]
    refine (hu'.rate tendsto_map (time N)).congr ?_
    exact (R.Q.old_near hm hx).mono fun _ hi => hi.symm.fun_comp (C.oldCoefficient v.W e l)
  have h := j.division d w hb hξ R hm hab hn (nsmul_nonneg he t) hl' hq' hf k hc
  rw [hu,hv] at h
  exact h

end Adjusted

end Hilbert16.Insertion.Vertex.Centre

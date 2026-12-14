module

public import Hilbert16.Insertion.SquareImage

@[expose] public section

/-! Raw differential calculations with division by factors
having nonzero joint limits. They have bounded derivatives of
every order before any of the width slots are solved. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem Core.inv_limit {l : Filter V} {f : V → ℝ} (h : Core l f) {c : ℝ}
    (hc : c ≠ 0) (ht : Tendsto f l (𝓝 c)) : Core l f⁻¹ := by
  let u := fun x : ℝ => x⁻¹
  have ha : AnalyticAt ℝ u c := analyticAt_id.inv hc
  have hh : Core (𝓝 c) u := by
    refine ⟨ha.eventually_analyticAt,fun j => ?_⟩
    have hj : ContinuousAt (iteratedFDeriv ℝ j u) c := ha.contDiffAt.continuousAt_iteratedFDeriv le_rfl
    exact ⟨_,hj.tendsto.norm.eventually (eventually_le_nhds (lt_add_one _))⟩
  have hy := hh.along (0 : V →L[ℝ] ℝ) h (by simpa only [zero_apply,zero_add] using ht)
  simp only [zero_apply,zero_add] at hy
  exact hy

inductive Unscaled (l : Filter V) (S : Set (V → ℝ)) : (V → ℝ) → Prop
  | input {f} (hf : f ∈ S) : Unscaled l S f
  | constant (c : ℝ) : Unscaled l S (fun _ => c)
  | add {f g} (h : Unscaled l S f) (k : Unscaled l S g) : Unscaled l S (f+g)
  | neg {f} (h : Unscaled l S f) : Unscaled l S (-f)
  | mul {f g} (h : Unscaled l S f) (k : Unscaled l S g) : Unscaled l S (f*g)
  | inv {f} (h : Unscaled l S f) {c} (hc : c ≠ 0) (ht : Tendsto f l (𝓝 c)) : Unscaled l S f⁻¹
  | diff {f} (h : Unscaled l S f) (v : V) : Unscaled l S (Scales.diff f v)

namespace Unscaled
def ring (l : Filter V) (S : Set (V → ℝ)) : Subring (V → ℝ) where
  carrier := {f | Unscaled l S f}
  one_mem' := constant 1
  zero_mem' := constant 0
  add_mem' := add
  neg_mem' := neg
  mul_mem' := mul

variable {l : Filter V} {S : Set (V → ℝ)} {f : V → ℝ} (h : Unscaled l S f)
include h

theorem core (hs : ∀ f ∈ S, Core l f) : Core l f := by
  induction h with
  | input hf => exact hs _ hf
  | constant c => exact Core.const c
  | add _ _ ih ik => exact ih.add ik
  | neg _ ih => exact ih.map (-ContinuousLinearMap.id ℝ ℝ)
  | mul _ _ ih ik => exact ih.smul ik
  | inv _ hc ht ih => exact ih.inv_limit hc ht
  | diff _ v ih => exact ih.diff.map (ContinuousLinearMap.apply ℝ ℝ v)

theorem calculated [FiniteDimensional ℝ V] {D : Chart} {L : HitFloor} {U : Set D.Scalar}
    (q : D.box.X × D.box.Y →L[ℝ] V) (hq : Surjective q) (ht : Tendsto q D.box.ranges l)
    (ha : ∀ f ∈ S, Core l f) (hs : ∀ f ∈ S, Calculated D L U (f ∘ q)) : Calculated D L U (f ∘ q) := by
  induction h with
  | input hf => exact hs _ hf
  | constant c => exact .constant c
  | add _ _ ih ik => exact ih.add ik
  | neg _ ih => exact ih.neg
  | mul _ _ ih ik => exact ih.mul ik
  | inv h hc hu ih =>
    have he := hu.comp ht
    have hp := ((h.core ha).pre q ht).analytic
    exact ih.inv ⟨JointFactor.of_limit hc he,Floor.visible_of_limit (he.comp D.box.hits) hc,
      (Box.tendsto_nearby he (hp.mono fun _ h => h.continuousAt)).eventually_ne hc⟩
  | diff _ v ih =>
    obtain ⟨w,rfl⟩ := hq v
    rw [← surj_diff q hq]
    exact ih.diff _

end Unscaled
end Hilbert16.Insertion

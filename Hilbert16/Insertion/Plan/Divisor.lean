module

public import Hilbert16.Insertion.Plan.Horizontal
public import Hilbert16.Insertion.CentreDivisor
public import Hilbert16.Insertion.ProgramPlan

@[expose] public section

/-! Joint divisors remain visible under a negligible displacement onto a regular graph. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}

variable (w : K.WidthRules) {x : ℕ → X.points}
include w

theorem Horizontal.weight (he : Horizontal L x X.box.atHit) (a : Exponent X.chart.n)
    (hv : L.Visible (X.chart.values (X.chart.W.monomial a))) :
    L.Visible (X.chart.W.monomial a ∘ x) := by
  rcases lt_trichotomy a 0 with h|rfl|h
  · have ht := (X.chart.W.large h _).comp (he.goes X.box.hits)
    exact ⟨0,1,one_pos,(ht.eventually_ge_atTop 1).mono fun _ h => by
      rw [pow_zero,mul_one,Real.norm_eq_abs]; exact h.trans (le_abs_self _)⟩
  · rw [X.chart.W.one]
    exact Floor.visible_of_limit tendsto_const_nhds one_ne_zero
  have hb := w.slope (.intro X.graph X.good (K.weight X.good a)) (bounded_of_limit (X.chart.W.small h _))
  exact visible_near hv (he.move X.box.hits hb)

variable {F : X.box.Scalar} {A : X.box.Axis} {t : A.rest.Scalar}
    (ht : A.RootGraph F t) {H : StateGraph X.system A.rest}
    (he : H.push =ᶠ[A.rest.nearby] X.graph.push ∘ A.plan t)
    (hm : Horizontal L (A.plan t ∘ A.rest.atHit) X.box.atHit)
include ht he hm

theorem Divisor.near {f : X.box.Scalar} (h : Divisor X.chart L f) :
    Divisor H.chart L (f ∘ A.plan t) := by
  obtain ⟨a,c,hc,hl,hv⟩ := h.represent
  have hh := hl.comp ht.plan_goes
  have hb := hm.weight w a hv
  refine ⟨⟨a,c,hc,?_⟩,?_,ht.nearby.eventually h.nonzero⟩
  · have hu : H.W.monomial a =ᶠ[A.rest.ranges] X.graph.W.monomial a ∘ A.plan t := by
      rw [H.mono,X.graph.mono]
      exact (he.filter_mono A.rest.ranges_le_nearby).fun_comp (X.system.W.monomial a)
    refine hh.congr' ?_
    exact hu.mono fun z hz => congrArg (f (A.plan t z) / ·) hz.symm
  exact ((Floor.visible_of_limit (hh.comp A.rest.hits) hc).mul hb).congr
    (.of_forall fun _ => div_mul_cancel₀ _ (X.chart.W.pos _ _).ne')

end Hilbert16.Insertion

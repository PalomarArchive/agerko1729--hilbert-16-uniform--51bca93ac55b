module

public import Hilbert16.Insertion.JointFactor

@[expose] public section

/-! Denominators after restriction need not themselves be powers of
nodes. A monomial times a regular factor suffices. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags
variable {K : GraphRules} {D : Chart} {f g : D.Scalar} {L : HitFloor}

theorem GraphRules.Signed.nonvanishing (hf : K.Signed D f) (hm : D.Monomial f) :
    ∀ᶠ z in D.box.nearby, f z ≠ 0 := by
  obtain ⟨a,ha⟩ := hm
  obtain ⟨A,_,hne⟩ := ha.first (hf.normalize a).asymptotic
  have ht := A.limit.self_of_nhds.eventually_ne hne
  apply eventually_bind.mpr
  filter_upwards [ht,hf.differentiated.analytic] with z hz hs
  exact hs.continuousAt.tendsto.eventually_ne (div_ne_zero_iff.mp hz).1

theorem GraphRules.Differential.inverse (T : K.Differential) (hf : K.Signed D f)
    (hm : D.Monomial f) : K.Signed D f⁻¹ := by
  obtain ⟨a,ha⟩ := hm
  have h := T.inv (hf.normalize a) ha
  have he : f⁻¹ = (D.W.monomial a)⁻¹ * (D.W.normalize a f)⁻¹ := by
    funext z
    change (f z)⁻¹ = (D.W.monomial a z)⁻¹ * (f z / D.W.monomial a z)⁻¹
    rw [inv_div,div_eq_mul_inv,← mul_assoc,inv_mul_cancel₀ (D.W.pos _ _).ne',one_mul]
  rw [he]
  exact hf.from_mem ((K.algebra D).mul_mem (hf.inverse_weight a).mem h.mem)

structure Divisor (D : Chart) (L : HitFloor) (f : D.Scalar) : Prop where
  joint : JointFactor D f
  visible : L.Visible (D.values f)
  nonzero : ∀ᶠ q in D.box.nearby, f q ≠ 0

namespace Divisor

theorem monomial (h : Divisor D L f) : D.Monomial f := h.joint.monomial

theorem of_signed (hf : K.Signed D f) (hm : D.Monomial f) (hv : L.Visible (D.values f)) :
    Divisor D L f := ⟨JointFactor.of_signed hm hf,hv,hf.nonvanishing hm⟩

theorem stable (hf : K.Signed D f) (hm : D.box.Stable f) : Divisor D L f :=
  of_signed hf (Chart.monomial_of_stable hm) (hm.visible L)

theorem unit : Divisor D L 1 :=
  ⟨JointFactor.of_limit one_ne_zero tendsto_const_nhds,
    Floor.visible_of_limit tendsto_const_nhds one_ne_zero,Eventually.of_forall fun _ => one_ne_zero⟩

theorem congr (h : Divisor D L f) (he : f =ᶠ[D.box.nearby] g) : Divisor D L g := by
  have he' := he.filter_mono D.box.ranges_le_nearby
  exact ⟨h.joint.congr he',h.visible.congr (D.box.hits.eventually he'),
    (he.and h.nonzero).mono fun _ h => h.1 ▸ h.2⟩

theorem mul (h : Divisor D L f) (k : Divisor D L g) : Divisor D L (f*g) :=
  ⟨h.joint.mul k.joint,h.visible.mul k.visible,
    (h.nonzero.and k.nonzero).mono fun _ h => mul_ne_zero h.1 h.2⟩

theorem weight (a : Exponent D.n) (hv : L.Visible (D.values (D.W.monomial a))) :
    Divisor D L (D.W.monomial a) :=
  ⟨JointFactor.weight a,hv,Eventually.of_forall fun _ => (D.W.pos _ _).ne'⟩

end Divisor
end Hilbert16.Insertion

module

public import Hilbert16.Insertion.Divisor

@[expose] public section

/-! A differential formula on a graph can be recorded by bounded
leaves on the larger space. The denominator only has to be a
visible monomial times a unit *on the graph*. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags
variable {X : Type} (R : Subring (X → ℝ)) {D : Chart} (L : HitFloor) (p : D.box.X × D.box.Y → X)

def Cleared (f : D.Scalar) :=
  ∃ u ∈ R, ∃ w ∈ R, Divisor D L (w ∘ p) ∧ f =ᶠ[D.box.nearby] (u/w) ∘ p

namespace Cleared
variable {R L p} {f g : D.Scalar}

theorem from_base {u : X → ℝ} (h : u ∈ R) : Cleared (D := D) R L p (u ∘ p) :=
  ⟨u,h,1,R.one_mem,Divisor.unit,by rw [div_one]⟩

theorem congr (h : Cleared R L p f) (he : f =ᶠ[D.box.nearby] g) : Cleared R L p g := by
  obtain ⟨u,hu,w,hw,hd,he'⟩ := h
  exact ⟨u,hu,w,hw,hd,he.symm.trans he'⟩

theorem add (h : Cleared R L p f) (k : Cleared R L p g) : Cleared R L p (f+g) := by
  obtain ⟨u,hu,w,hw,hd,he⟩ := h
  obtain ⟨v,hv,t,ht,hb,ha⟩ := k
  refine ⟨u*t + v*w,R.add_mem (R.mul_mem hu ht) (R.mul_mem hv hw),w*t,R.mul_mem hw ht,hd.mul hb,?_⟩
  filter_upwards [he,ha,hd.nonzero,hb.nonzero] with z hz hh hi hj
  dsimp only [comp_apply,Pi.add_apply,Pi.mul_apply,Pi.div_apply] at *
  rw [hz,hh]
  field_simp

theorem neg (h : Cleared R L p f) : Cleared R L p (-f) := by
  obtain ⟨u,hu,w,hw,hd,he⟩ := h
  refine ⟨-u,R.neg_mem hu,w,hw,hd,?_⟩
  filter_upwards [he] with z hz
  rw [Pi.neg_apply,hz]
  exact (neg_div _ _).symm

theorem mul (h : Cleared R L p f) (k : Cleared R L p g) : Cleared R L p (f*g) := by
  obtain ⟨u,hu,w,hw,hd,he⟩ := h
  obtain ⟨v,hv,t,ht,hb,ha⟩ := k
  refine ⟨u*v,R.mul_mem hu hv,w*t,R.mul_mem hw ht,hd.mul hb,?_⟩
  filter_upwards [he,ha] with z hz hh
  rw [Pi.mul_apply,hz,hh]
  exact div_mul_div_comm _ _ _ _

theorem inv (h : Cleared R L p f) (hf : Divisor D L f) : Cleared R L p f⁻¹ := by
  obtain ⟨u,hu,w,hw,hd,he⟩ := h
  refine ⟨w,hw,u,hu,(hf.mul hd).congr ?_,?_⟩
  · filter_upwards [he,hd.nonzero] with z hz hq
    rw [Pi.mul_apply,hz]
    exact div_mul_cancel₀ _ hq
  filter_upwards [he] with z hz
  rw [Pi.inv_apply,hz]
  exact inv_div _ _

def ring (R : Subring (X → ℝ)) (L : HitFloor) (p : D.box.X × D.box.Y → X) : Subring D.Scalar where
  carrier := {f | Cleared R L p f}
  zero_mem' := from_base R.zero_mem
  one_mem' := from_base R.one_mem
  neg_mem' := neg
  add_mem' := add
  mul_mem' := mul

theorem signed {K : GraphRules} (T : K.Differential) (W : K.WidthRules)
    (hk : ∀ u ∈ R, K.Signed D (u ∘ p)) (h : Cleared R L p f) : K.Signed D f := by
  obtain ⟨u,hu,w,hw,hd,he⟩ := h
  have hv := hk u hu
  have hm := T.inverse (hk w hw) hd.monomial
  have hj := hv.from_mem ((K.algebra D).mul_mem hv.mem hm.mem)
  rw [← div_eq_mul_inv] at hj
  exact GraphRules.Signed.germ W hj he.symm

end Cleared
end Hilbert16.Insertion

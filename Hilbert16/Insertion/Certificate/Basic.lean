module

public import Hilbert16.Insertion.Cleared

@[expose] public section

/-! # Cleared expressions with a visible, signed denominator -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags
variable (K : GraphRules) {X : Type} (R : Subring (X → ℝ)) {D : Chart} (L : HitFloor) (p : D.box.X × D.box.Y → X)

def Certified (f : D.Scalar) :=
  ∃ u ∈ R, ∃ w ∈ R, Divisor D L (w ∘ p) ∧ w ∘ p ∈ K.algebra D ∧ f =ᶠ[D.box.nearby] (u/w) ∘ p

namespace Certified
variable {K R L p} {f g : D.Scalar}

theorem from_base {u : X → ℝ} (h : u ∈ R) : Certified (D := D) K R L p (u ∘ p) :=
  ⟨u,h,1,R.one_mem,Divisor.unit,(K.algebra D).one_mem,by rw [div_one]⟩

theorem congr (h : Certified K R L p f) (he : f =ᶠ[D.box.nearby] g) : Certified K R L p g := by
  obtain ⟨u,hu,w,hw,hd,hW,he'⟩ := h
  exact ⟨u,hu,w,hw,hd,hW,he.symm.trans he'⟩

theorem add (h : Certified K R L p f) (k : Certified K R L p g) : Certified K R L p (f+g) := by
  obtain ⟨u,hu,w,hw,hd,hW,he⟩ := h
  obtain ⟨v,hv,t,ht,hb,hT,ha⟩ := k
  refine ⟨u*t + v*w,R.add_mem (R.mul_mem hu ht) (R.mul_mem hv hw),w*t,R.mul_mem hw ht,hd.mul hb,(K.algebra D).mul_mem hW hT,?_⟩
  filter_upwards [he,ha,hd.nonzero,hb.nonzero] with z hz hh hi hj
  dsimp only [comp_apply,Pi.add_apply,Pi.mul_apply,Pi.div_apply] at *
  rw [hz,hh]
  field_simp

theorem neg (h : Certified K R L p f) : Certified K R L p (-f) := by
  obtain ⟨u,hu,w,hw,hd,hW,he⟩ := h
  refine ⟨-u,R.neg_mem hu,w,hw,hd,hW,?_⟩
  filter_upwards [he] with z hz
  rw [Pi.neg_apply,hz]
  exact (neg_div _ _).symm

theorem mul (h : Certified K R L p f) (k : Certified K R L p g) : Certified K R L p (f*g) := by
  obtain ⟨u,hu,w,hw,hd,hW,he⟩ := h
  obtain ⟨v,hv,t,ht,hb,hT,ha⟩ := k
  refine ⟨u*v,R.mul_mem hu hv,w*t,R.mul_mem hw ht,hd.mul hb,(K.algebra D).mul_mem hW hT,?_⟩
  filter_upwards [he,ha] with z hz hh
  rw [Pi.mul_apply,hz,hh]
  exact div_mul_div_comm _ _ _ _

theorem inv (h : Certified K R L p f) (hf : Divisor D L f) (hs : f ∈ K.algebra D)
    (W : K.WidthRules) : Certified K R L p f⁻¹ := by
  obtain ⟨u,hu,w,hw,hd,hW,he⟩ := h
  have hh : f*(w ∘ p) =ᶠ[D.box.nearby] u ∘ p := by
    filter_upwards [he,hd.nonzero] with z hz hq
    rw [Pi.mul_apply,hz]
    exact div_mul_cancel₀ _ hq
  refine ⟨w,hw,u,hu,(hf.mul hd).congr hh,W.germ ((K.algebra D).mul_mem hs hW) hh,?_⟩
  filter_upwards [he] with z hz
  rw [Pi.inv_apply,hz]
  exact inv_div _ _

def ring (K : GraphRules) (R : Subring (X → ℝ)) (L : HitFloor) (p : D.box.X × D.box.Y → X) : Subring D.Scalar where
  carrier := {f | Certified K R L p f}
  zero_mem' := from_base R.zero_mem
  one_mem' := from_base R.one_mem
  neg_mem' := neg
  add_mem' := add
  mul_mem' := mul

theorem cleared (h : Certified K R L p f) : Cleared R L p f := by
  obtain ⟨u,hu,w,hw,hd,_,he⟩ := h
  exact ⟨u,hu,w,hw,hd,he⟩

end Certified
end Hilbert16.Insertion


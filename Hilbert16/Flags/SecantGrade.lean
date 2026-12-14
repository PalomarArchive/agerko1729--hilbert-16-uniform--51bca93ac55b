module

public import Hilbert16.Flags.ResponseTransition

@[expose] public section

/-! First differences with a second-order error at an
exponentially short step. Products add the two base orders. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags
open Transfer Spectrum Expansion Implicit
variable {X : Type} {l : Filter X} {Z : X → ℂ}
    (hz : Tendsto (Complex.re ∘ Z) l atTop)
local notation "U" => Complex.re ∘ Z
local notation "G" => valueGrade hz

namespace Grade
variable {T : Type} [CommRing T] (L : Grade T) (a b c : ℝ) (s : T)

structure Secant (f h w : T) : Prop where
  base : L.holds b f
  slope : L.holds b h
  error : L.holds (2*a+b) (w-f-s*h)

variable {L a b c s} {f h w f' h' w' : T}

theorem Secant.weaker (k : L.Secant a b s f h w) (hc : c ≤ b) : L.Secant a c s f h w :=
  ⟨L.weaken k.base hc,L.weaken k.slope hc,L.weaken k.error (by linarith)⟩

theorem Secant.move (k : L.Secant a b s f h w) (hu : 0 ≤ a) (hs : L.holds a s) :
    L.holds (a+b) (w-f) := by
  have ht := L.add (L.weaken k.error (show a+b ≤ 2*a+b by linarith)) (L.mul hs k.slope)
  rwa [sub_add_cancel] at ht

theorem Secant.minus (k : L.Secant a b s f h w) (m : L.Secant a b s f' h' w') :
    L.Secant a b s (f-f') (h-h') (w-w') := by
  refine ⟨L.sub k.base m.base,L.sub k.slope m.slope,?_⟩
  rw [show w-w'-(f-f')-s*(h-h') = (w-f-s*h)-(w'-f'-s*h') by ring]
  exact L.sub k.error m.error

theorem Secant.product (k : L.Secant a b s f h w) (m : L.Secant a c s f' h' w')
    (hu : 0 ≤ a) (hs : L.holds a s) :
    L.Secant a (b+c) s (f*f') (f*h'+h*f') (w*w') := by
  refine ⟨L.mul k.base m.base,L.add (L.mul k.base m.slope) (L.mul k.slope m.base),?_⟩
  rw [show w*w'-f*f'-s*(f*h'+h*f') = (w-f)*(w'-f')+(w-f-s*h)*f'+f*(w'-f'-s*h') by ring]
  exact L.add (L.add (L.weaken (L.mul (k.move hu hs) (m.move hu hs)) (by linarith))
    (L.weaken (L.mul k.error m.base) (by linarith))) (L.weaken (L.mul k.base m.error) (by linarith))

theorem Secant.sum {I : Type} (t : Finset I) {f h w : I → T}
    (hk : ∀ i ∈ t,L.Secant a b s (f i) (h i) (w i)) :
    L.Secant a b s (∑ i ∈ t,f i) (∑ i ∈ t,h i) (∑ i ∈ t,w i) := by
  refine ⟨L.sum (fun i hi => (hk i hi).base),L.sum (fun i hi => (hk i hi).slope),?_⟩
  rw [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  exact L.sum fun i hi => (hk i hi).error

theorem Secant.precision (k : L.Secant a b s f h w) {t : T} (ht : L.holds (-a) t) (he : t*s=1)
    (hf : L.holds (a+c) f) (hw : L.holds (a+c) w) (hc : c ≤ a+b) : L.holds c h := by
  have hu := L.sub (L.sub hw hf) (L.weaken k.error (show a+c ≤ 2*a+b by linarith))
  rw [sub_sub_cancel] at hu
  have hv := L.mul ht hu
  rwa [neg_add_cancel_left,← mul_assoc,he,one_mul] at hv

end Grade

end Hilbert16.Flags

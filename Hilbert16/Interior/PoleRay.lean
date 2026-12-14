module

public import Hilbert16.Interior.PoleInput

@[expose] public section

/-!
# The exact scalar equation on one side of a moving pole (§12.19)

The numerator includes the velocity of the selected real center.
Every pole is separated from the physical state by at least the
real displacement to a nearest center.
-/

noncomputable section
open Set Filter
namespace Hilbert16.Interior.Poles
open Scalar Base

structure Ray (m : ℕ) where
  pole : Option (Fin (m+1))
  right : Bool
  deriving Fintype

variable {m : ℕ}

namespace Ray

variable (r : Ray m)

def sign : ℝ := if r.right then 1 else -1
def center (b : Coeff m) := r.pole.elim 0 (fun i => (b i).re)
def offset (b : Coeff m) (y : ℝ) := r.sign*(y-r.center b)
def poleAt (b : Coeff m) (i : Fin (m+1)) : ℂ := r.sign*(b i-r.center b)
def translated (a b : Coeff m) := dilate (shift a (r.center b)) r.sign
def cleared (a q b v : Coeff m) (i : Fin (m+1)) :=
  (r.sign:ℂ)*(r.translated q b i - r.center v * r.translated a b i)

theorem square : r.sign*r.sign = 1 := by unfold sign; split <;> norm_num
theorem unit : |r.sign| = 1 := by unfold sign; split <;> norm_num

theorem restore (b : Coeff m) (y : ℝ) : r.center b + r.sign*r.offset b y = y := by
  rw [offset,← mul_assoc,r.square,one_mul,add_sub_cancel]

theorem translate (a b : Coeff m) (u : ℂ) :
    poly (r.translated a b) u = poly a (r.center b + r.sign*u) := by
  rw [translated,poly_dilate,poly_shift]

theorem translate_offset (a b : Coeff m) (y : ℝ) :
    poly (r.translated a b) (r.offset b y) = poly a y := by
  rw [translate,← Complex.ofReal_mul,← Complex.ofReal_add,r.restore]

theorem clear (a q b v : Coeff m) (u : ℂ) :
    poly (r.cleared a q b v) u =
      r.sign * (poly (r.translated q b) u - r.center v * poly (r.translated a b) u) := by
  simp only [poly,cleared,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem distance (b : Coeff m) (y : ℝ) (i : Fin (m+1)) :
    ‖(r.offset b y:ℂ) - r.poleAt b i‖ = ‖(y:ℂ) - b i‖ := by
  have h : (r.offset b y:ℂ) - r.poleAt b i = r.sign*((y:ℂ)-b i) := by
    simp only [offset,poleAt,Complex.ofReal_mul,Complex.ofReal_sub]
    ring
  rw [h,norm_mul,Complex.norm_real,Real.norm_eq_abs,r.unit,one_mul]

theorem factor {a b : Coeff m} {k : Fin (m+1)} (h : ListAt a b k) (u : ℂ) :
    poly (r.translated a b) u =
      a k*(r.sign:ℂ)^k.val * ∏ j : Fin k.val, (u-r.poleAt b (index k j)) := by
  have he (i : Fin (m+1)) : (r.center b:ℂ)+r.sign*u-b i = r.sign*(u-r.poleAt b i) := by
    have hs : (r.sign:ℂ)*r.sign = 1 := by exact_mod_cast r.square
    unfold poleAt
    linear_combination (b i-r.center b)*hs
  simp [translate,h.factor,he,Finset.prod_mul_distrib,mul_assoc]

theorem center_hasDerivAt {b : ℝ → Coeff m} {v : Coeff m} {x : ℝ}
    (hv : ∀ i, HasDerivAt (fun t => b t i) (v i) x) :
    HasDerivAt (fun t => r.center (b t)) (r.center v) x := by
  unfold center
  cases r.pole with
  | none => exact hasDerivAt_const ..
  | some i => exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hv i)

theorem motion {a q : Coeff m} {b : ℝ → Coeff m} {v : Coeff m} {y : ℝ → ℝ} {x d : ℝ}
    (hv : ∀ i, HasDerivAt (fun t => b t i) (v i) x) (hy : HasDerivAt y d x)
    (he : poly q (y x) = poly a (y x)*d) :
    let u := fun t => r.offset (b t) (y t)
    HasDerivAt u (r.sign*(d-r.center v)) x ∧
      poly (r.cleared a q (b x) v) (u x) = poly (r.translated a (b x)) (u x) * deriv u x := by
  have hd : HasDerivAt (fun t => r.offset (b t) (y t)) (r.sign*(d-r.center v)) x :=
    (hy.sub (r.center_hasDerivAt hv)).const_mul _
  refine ⟨hd,?_⟩
  rw [hd.deriv,clear,translate_offset,translate_offset,he]
  push_cast
  ring

end Ray

theorem nearest (k : Fin (m+1)) (b : Coeff m) (y : ℝ) :
    ∃ r : Ray m, r.offset b y = |y-r.center b| ∧
      ∀ j : Fin k.val, r.offset b y ≤ ‖(r.offset b y:ℂ) - r.poleAt b (index k j)‖ := by
  classical
  obtain ⟨r,_,hr⟩ := Finset.exists_min_image Finset.univ (fun r : Ray m => |y-r.center b|)
    ⟨⟨none,true⟩,Finset.mem_univ _⟩
  let s : Ray m := ⟨r.pole,decide (r.center b ≤ y)⟩
  have hc : s.center b = r.center b := rfl
  have he : s.offset b y = |y-s.center b| := by
    rw [Ray.offset,hc]
    by_cases h : r.center b ≤ y
    · simp [s,Ray.sign,h,abs_of_nonneg (sub_nonneg.mpr h)]
    simp [s,Ray.sign,h,abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]
  refine ⟨s,he,fun j => ?_⟩
  rw [s.distance,he,hc]
  exact (hr ⟨some (index k j),true⟩ (Finset.mem_univ _)).trans (Complex.abs_re_le_norm ((y:ℂ)-b (index k j)))

end Hilbert16.Interior.Poles

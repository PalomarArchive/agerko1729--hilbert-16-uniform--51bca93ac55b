module

public import Hilbert16.Interior.SceneState
public import Hilbert16.Interior.BoxSimple

@[expose] public section

/-! # Moving scalar rational equations along actual planar fields -/

noncomputable section
open Set Filter
open scoped Topology ComplexConjugate
namespace Hilbert16.Interior.Scene
open Scalar Dulac

variable {α : Type} {U : Generic α}

def equation (V : α → Plane → Plane) (C : Clock U) (D : Coordinate U)
    (f : Line α → ℝ → ℂ) (valid : Line α → ℝ → Prop) :=
  ∀ᶠ z in U.base, ∀ y, valid z (D.val z y) →
    let v := V z.1 (z.2,y)
    v.1 ≠ 0 ∧ (↑(C.offset z*D.speed z y v/v.1):ℂ) = f z (D.val z y)

variable {V : α → Plane → Plane} {C : Clock U} {D : Coordinate U}
  {f g : Line α → ℝ → ℂ} {P Q : Line α → ℝ → Prop}

theorem equation.restrict (h : equation V C D f P)
    (he : ∀ᶠ z in U.base, ∀ y, Q z y → P z y ∧ f z y = g z y) : equation V C D g Q := by
  filter_upwards [h,he] with z h he y hy
  obtain ⟨hp,hq⟩ := he _ hy
  rw [← hq]
  exact h y hp

theorem equation.transform (h : equation V C D f P) (T : Clock U) {c s : RealAt α}
    (hc : RealExpr U c) (hs : RealExpr U s) (hn : ∀ᶠ z in U.base, s z ≠ 0)
    (he : ∀ᶠ z in U.base, ∀ t, Q z t → P z (c z+s z*t) ∧
      g z t = (↑(T.offset z / C.offset z / s z):ℂ)*f z (c z+s z*t) -
        ↑(T.offset z*(dx c z+dx s z*t)/s z)) :
    equation V T (D.transform hc hs hn) g Q := by
  filter_upwards [h,hn,he,C.valid,D.transform_speed hc hs hn] with z h hn' he ht hd y hy
  let R := D.transform hc hs hn
  let v := V z.1 (z.2,y)
  let t := R.val z y
  have hv : c z+s z*t = D.val z y := by
    unfold t R
    rw [Coordinate.transform_val,mul_div_cancel₀ _ hn',add_sub_cancel]
  obtain ⟨hp,hg⟩ := he t hy
  rw [hv] at hp hg
  obtain ⟨hnv,hf⟩ := h y hp
  refine ⟨hnv,?_⟩
  change v.1 ≠ 0 at hnv
  have hl := hd y v
  have hr : T.offset z*R.speed z y v/v.1 = T.offset z/C.offset z/s z *
      (C.offset z*D.speed z y v/v.1) - T.offset z*(dx c z+dx s z*t)/s z := by
    field_simp
    linear_combination T.offset z*hl
  rw [hg,← hf,← Complex.ofReal_mul,← Complex.ofReal_sub]
  exact congrArg Complex.ofReal hr

structure Field (U : Generic α) (m : ℕ) where
  clock : Clock U
  state : Coordinate U
  gain : ScalarAt α
  num : Line α → Coeff m
  den : Line α → Coeff m
  hg : Expr U gain
  hn : ∀ i, Expr U (fun z => num z i)
  hd : ∀ i, Expr U (fun z => den z i)
  real : ∀ᶠ z in U.line, conj (gain z) = gain z ∧ RealVector (num z) ∧ RealVector (den z)
  active : ∀ᶠ z in U.base, gain z ≠ 0

namespace Field
variable {m : ℕ} (A : Field U m)

def value (z : Line α) (t : ℝ) := A.gain z * poly (A.num z) t / poly (A.den z) t
def valid (z : Line α) (t : ℝ) := poly (A.den z) t ≠ 0
def trueFor (V : α → Plane → Plane) := equation V A.clock A.state A.value A.valid

structure Node where
  n : Coeff m
  d : Coeff m
  y : ℝ
  nonzero : n ≠ 0
  regular : poly d y ≠ 0
  num_limit : Tendsto A.num U.line (𝓝 n)
  den_limit : Tendsto A.den U.line (𝓝 d)
  state_limit : Tendsto A.state.sample U.filter (𝓝 y)

end Field
end Hilbert16.Interior.Scene


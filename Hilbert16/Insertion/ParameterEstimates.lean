module

public import Hilbert16.Insertion.ParameterLift
public import Hilbert16.Insertion.RelativeWidth
public import Hilbert16.Insertion.Divided

@[expose] public section

/-! Value comparisons along the displaced width graph. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.Parameter.Solution
open Elimination Box Flags
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {a : Exponent (D.n+1)} {A : B.Axis} {F : B.Scalar} {m : ℕ} {C : A.Contacts F m}
  {P : Parameter} (V : Parameter.Solution P G a C)

variable {ι : Type*} {l : Filter ι} {q : ι → (P.axis A).rest.X × (P.axis A).rest.Y} {v : ℝ}

structure Trial (q : ι → (P.axis A).rest.X × (P.axis A).rest.Y) (l : Filter ι) (v : ℝ) : Prop where
  large : Tendsto (P.lower A ∘ q) l A.rest.ranges
  small : Tendsto (V.width ∘ q) l (𝓝 0)
  value : Tendsto (fun i => (q i).2.2) l (𝓝 v)
  equal : ∀ᶠ i in l, V.calibrated.project (q i) = V.project (q i)

abbrev radius (_V : P.Solution G a C) := baseWidth C G a ∘ P.lower A

namespace Trial
variable {V} (T : V.Trial q l v)
include T

theorem shifted : Tendsto (V.height ∘ q) l (𝓝 0) := by
  have ht := T.small.mul T.value
  rw [zero_mul] at ht
  exact ht.congr' (Eventually.of_forall fun i => (V.height_eq (q i)).symm)

theorem base_small : Tendsto (V.radius ∘ q) l (𝓝 0) :=
  (G.W.small V.pos _).comp ((realize_limit C).comp (T.large.prodMk tendsto_const_nhds))

variable (hg : G.Tame) (hf : BoundedSlope B.ranges (pivot C))
include hg hf

theorem relative : Tendsto (fun i => V.width (q i) / V.radius (q i)) l (𝓝 1) := by
  let s := fun i => movedWidth C G a (P.lower A (q i),V.height (q i))
  have he : s =ᶠ[l] V.width ∘ q := T.equal.mono fun _ h => congrArg (G.W.monomial a) h
  have ht : Tendsto (fun i => V.height (q i) / s i) l (𝓝 v) := by
    refine T.value.congr' ?_
    filter_upwards [he] with i hi
    rw [hi,comp_apply,V.height_eq,mul_div_cancel_left₀ _ (V.positive _).ne']
  have hu := relative_moved C hg hf V.pos T.large T.shifted ht
  exact hu.congr' (he.mono fun i h => congrArg (· / V.radius (q i)) h)

theorem ratio : Tendsto (fun i => V.height (q i) / V.radius (q i)) l (𝓝 v) := by
  have ht := (T.relative hg hf).mul T.value
  rw [one_mul] at ht
  exact ht.congr' (Eventually.of_forall fun i => by simp only [V.height_eq,div_mul_eq_mul_div])

variable {c : ℝ} (hc : Tendsto (fun p => C.H p / baseWidth C G a p ^ (2*m.factorial)) A.rest.ranges (𝓝 c))
include hc

theorem mass : Tendsto (fun i => C.H (P.lower A (q i)) / V.width (q i)^(2*m.factorial)) l (𝓝 c) := by
  have hh := (hc.comp T.large).div ((T.relative hg hf).pow (2*m.factorial)) (by simp)
  rw [one_pow,div_one] at hh
  refine hh.congr' (Eventually.of_forall fun i => ?_)
  change C.H _ / V.radius (q i)^_ / (V.width (q i) / V.radius (q i))^_ = _
  have hn : V.radius (q i) ≠ 0 := (G.W.pos _ _).ne'
  rw [div_pow,div_div_div_cancel_right₀ (pow_ne_zero _ hn)]; rfl

theorem error : Tendsto (fun i => (F (V.calibrated.project (q i)) -
    A.field F (C.chart.restore (P.lower A (q i),V.radius (q i)*v))) / V.radius (q i)^m) l (𝓝 0) := by
  have hn (i : ι) : V.radius (q i) ≠ 0 := (G.W.pos _ _).ne'
  have he := C.divided_change T.large T.base_small (Eventually.of_forall hn)
    (T.ratio hg hf) tendsto_const_nhds ((hc.comp T.large).eventually (eventually_le_nhds (lt_add_one _)))
  refine he.congr' (Eventually.of_forall fun i => ?_)
  simp only [Contact.divided,comp_apply,sub_div]
  have hx : baseWidth C G a (P.lower A (q i)) ≠ 0 := hn i
  rw [mul_div_cancel₀ _ hx]
  rfl

end Trial
end Hilbert16.Insertion.Parameter.Solution

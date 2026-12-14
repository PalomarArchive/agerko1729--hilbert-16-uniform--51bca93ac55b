module

public import Hilbert16.Elimination.RegularField

@[expose] public section

/-!
# Width of a monomialized coefficient function (§8.89, step 5a)

The leading coefficient must be a unit at the limiting hit.
Positivity of that unit and strict order of the monomial
follow from the real values of the coefficient function.
-/

noncomputable section
open Filter Set Function Topology
namespace Hilbert16.Elimination
open Box Flags

namespace Scales
variable {D : Box} {n : ℕ} (W : Scales D n)

theorem monomial_nat (a : Exponent n) (k : ℕ) : W.monomial (k • a) = W.monomial a ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul,add,ih,pow_succ]

def fraction (a : Exponent n) (k : ℕ) : Exponent n := toLex fun i => ofLex a i / k

theorem nat_fraction (a : Exponent n) {k : ℕ} (hk : 0 < k) : k • fraction a k = a := by
  funext i
  change k • (ofLex a i / k) = ofLex a i
  rw [nsmul_eq_mul,mul_div_cancel₀ _ (by positivity)]

theorem fraction_pos {a : Exponent n} (ha : 0 < a) {k : ℕ} (hk : 0 < k) : 0 < fraction a k := by
  apply lt_of_not_ge
  intro hn
  apply ha.not_ge
  rw [← nat_fraction a hk]
  exact nsmul_nonpos hn _

end Scales

namespace Box.Axis
variable {B D : Box} {F : B.Scalar} {A : B.Axis} {m : ℕ} {C : A.Contacts F m}

/-- The unlifted map on the centre. The forward values only
have to approach the old box along fixed free slices. -/
structure CentreImage (C : A.Contacts F m) (D : Box) where
  σ : ℕ → ℕ
  inc : StrictMono σ
  forward : D.X × D.Y → B.X × A.E
  hit : ∀ᶠ i in atTop, forward (D.atHit i) = A.rest.atHit (σ i)
  large : Tendsto (forward ∘ D.slice) (atTop ×ˢ 𝓝 D.b) A.rest.ranges
  n : ℕ
  scales : Scales D n
  first : scales.First (C.H ∘ forward)
  regular : first.coeff D.b ≠ 0

namespace CentreImage
variable (R : CentreImage C D)

def unit := R.scales.normalize R.first.order (C.H ∘ R.forward)
def limit := R.first.coeff D.b

theorem converges : Tendsto R.unit D.ranges (𝓝 R.limit) := R.first.limit.self_of_nhds

theorem nonneg (q : D.X × D.Y) : 0 ≤ R.unit q := by
  refine div_nonneg ?_ (R.scales.pos _ _).le
  exact Finset.sum_nonneg (s := Finset.range (m-1)) fun j _ => (power_even m j).pow_nonneg (C.coeff (R.forward q) j)

theorem positive : 0 < R.limit :=
  lt_of_le_of_ne (ge_of_tendsto (R.converges.comp D.hits)
    (Eventually.of_forall fun i => R.nonneg (D.atHit i))) (Ne.symm R.regular)

theorem strict : 0 < R.first.order := by
  have h₀ := C.mass_limit.comp R.large
  have hb : D.BoundedValues (C.H ∘ R.forward) :=
    D.bounded_slice (h₀.abs.eventually (eventually_le_nhds (by norm_num : |(0:ℝ)| < 1)))
  refine (R.first.nonneg hb).lt_of_ne ?_
  intro he
  have ht := (R.converges.comp D.hits)
  rw [unit,← he,Scales.normalize_zero] at ht
  have hh := h₀.comp (tendsto_id.prodMk D.hy)
  exact R.regular (tendsto_nhds_unique ht hh)

def order := Scales.fraction R.first.order (2*m.factorial)
def width := R.scales.monomial R.order

theorem width_pos (q) : 0 < R.width q := R.scales.pos _ q

theorem small : Tendsto R.width D.ranges (𝓝 0) :=
  R.scales.small (Scales.fraction_pos R.strict (by positivity)) D.b

theorem identity (q) : C.H (R.forward q) / R.width q ^ (2*m.factorial) = R.unit q := by
  have he := R.scales.monomial_nat R.order (2*m.factorial)
  rw [order,Scales.nat_fraction _ (by positivity)] at he
  exact congrArg (C.H (R.forward q) / ·) (congrFun he q).symm

theorem mass : ∀ᶠ q in D.ranges, R.limit/2 ≤ C.H (R.forward q) / R.width q ^ (2*m.factorial) ∧
    C.H (R.forward q) / R.width q ^ (2*m.factorial) ≤ R.limit+1 := by
  simp_rw [R.identity]
  exact R.converges.eventually (Icc_mem_nhds (half_lt_self R.positive) (lt_add_one _))

def quotient (j : ℕ) : D.Scalar := fun q => quotients m (C.coeff (R.forward q)) (R.width q) j

theorem quotient_bound {j : ℕ} (hj : j < m-1) : D.BoundedValues (R.quotient j) := by
  apply bounded_slice (M := max 1 (R.limit+1))
  filter_upwards [(D.slice_limit D.b).eventually R.mass] with q hq
  apply bounded_coeff (c := quotients m (C.coeff (R.forward (D.slice q))) (R.width (D.slice q))) hj
  rw [mass_rescale]
  exact hq.2

end CentreImage
end Box.Axis
end Hilbert16.Elimination

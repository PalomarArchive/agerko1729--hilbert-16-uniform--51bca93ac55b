module

public import Hilbert16.Elimination.Targets
public import Hilbert16.Elimination.Ordinary
public import Hilbert16.Flags.Exponent

@[expose] public section

/-! Monomial order at moving ordinary targets. -/

noncomputable section
open Function Filter Set Asymptotics Topology
namespace Hilbert16.Elimination
open Flags

structure Scales (B : Box) (n : ℕ) where
  Z : Fin n → B.Scalar
  grows : ∀ y i, Tendsto (Z i) (B.free ×ˢ 𝓝 y) atTop
  separated : ∀ y i j, i < j → Z j =o[B.free ×ˢ 𝓝 y] Z i

  /-- Previously represented scalar fields entering this chart. -/
  seeds : Set B.Scalar := ∅

theorem Scales.equal {B : Box} {n : ℕ} {D E : Scales B n} (h : D.Z = E.Z)
    (hs : D.seeds = E.seeds) : D = E := by
  cases D
  cases E
  cases h
  cases hs
  rfl

/-- Exponents list the fastest scale first. -/
def Flagged.weights {ι : Type} [Fintype ι] {a : ℕ → ι → ℝ} (C : Flagged a) :
    Scales C.box (C.n+1) where
  Z := fun i => C.scales i.rev
  grows := fun y i => C.scales_grow y i.rev
  separated := fun y _ _ h => C.scales_ordered y (Fin.rev_lt_rev.mpr h)

namespace Scales
variable {B : Box} {n : ℕ} (D : Scales B n) {a : Exponent n}

def charge (a : Exponent n) : B.Scalar := ∑ i, ofLex a i • D.Z i
def monomial (a : Exponent n) : B.Scalar := fun q => Real.exp (-D.charge a q)

theorem pos (a) (q) : 0 < D.monomial a q := Real.exp_pos _

@[simp] theorem charge_zero : D.charge 0 = 0 := by
  change (∑ i, (0:ℝ) • D.Z i) = 0
  simp

theorem charge_neg (a) : D.charge (-a) = -D.charge a := by
  unfold charge
  change (∑ i, -(ofLex a i) • D.Z i) = _
  simp

theorem charge_add (a b) : D.charge (a+b) = D.charge a + D.charge b := by
  unfold charge
  change (∑ i, (ofLex a i + ofLex b i) • D.Z i) = _
  simp only [add_smul,Finset.sum_add_distrib]

@[simp] theorem one : D.monomial 0 = 1 := by ext q; simp [monomial]

theorem add (a b) : D.monomial (a+b) = D.monomial a * D.monomial b := by
  ext q; simp only [monomial,charge_add,Pi.add_apply,Pi.mul_apply,neg_add,Real.exp_add]

theorem charge_grows (h : 0 < a) (y : B.Y) : Tendsto (D.charge a) (B.free ×ˢ 𝓝 y) atTop := by
  obtain ⟨i,hi,hp⟩ := h
  change 0 < ofLex a i at hp
  have hs (j : Fin n) (hj : j ≠ i) (hn : ofLex a j ≠ 0) : D.Z j =o[B.free ×ˢ 𝓝 y] D.Z i := by
    rcases lt_or_gt_of_ne hj with he | he
    · exact (hn (hi j he).symm).elim
    exact D.separated y i j he
  apply grows_of_remainder (D.grows y i) hp
  simpa only [charge,add_zero] using dominant_sum (b := 0) (isLittleO_zero _ _) hs

theorem small (h : 0 < a) (y : B.Y) : Tendsto (D.monomial a) (B.free ×ˢ 𝓝 y) (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (D.charge_grows h y))

theorem large (h : a < 0) (y : B.Y) : Tendsto (D.monomial a) (B.free ×ˢ 𝓝 y) atTop := by
  have hh := D.charge_grows (neg_pos.mpr h) y
  rw [D.charge_neg] at hh
  exact Real.tendsto_exp_atTop.comp hh

def normalize (a : Exponent n) (F : B.Scalar) : B.Scalar := F / D.monomial a

theorem same (a) (F : B.Scalar) : B.SameZeros F (D.normalize a F) := by
  refine Eventually.of_forall fun _ => Eventually.of_forall fun q => ?_
  simp [normalize,(D.pos a q).ne']

def leading (a : Exponent n) (F : B.Scalar) (g : B.Y → ℝ) (hg : AnalyticAt ℝ g B.b)
    (hn : ¬ g =ᶠ[𝓝 B.b] 0)
    (ht : ∀ᶠ y in 𝓝 B.b, Tendsto (D.normalize a F) (B.free ×ˢ 𝓝 y) (𝓝 (g y))) :
    B.Leading F where
  monomial := D.monomial a
  normalized := D.normalize a F
  coeff := g
  analytic := hg
  nonzero := hn
  factors := Eventually.of_forall fun q => (mul_div_cancel₀ (F q) (D.pos a q).ne').symm
  limit := ht
  order := by
    rcases lt_trichotomy a 0 with h | rfl | h
    · right
      exact Eventually.of_forall fun y => ⟨1,one_pos,
        ((D.large h y).eventually_ge_atTop 1).mono fun q hq => hq.trans (le_abs_self _)⟩
    · right
      exact Eventually.of_forall fun y => ⟨1,one_pos,Eventually.of_forall fun q => by simp⟩
    exact Or.inl (Eventually.of_forall (D.small h))

end Scales
end Hilbert16.Elimination

module

public import Hilbert16.Interior.SceneChild

@[expose] public section

/-! # Clearing the linear Euler correction with an arbitrary gain -/

noncomputable section
open Set Filter
open scoped Topology ComplexConjugate
namespace Hilbert16.Interior.Scene
open Scalar Dulac

variable {α : Type} {U : Generic α} {m : ℕ} {a : Line α → Coeff m}

theorem Expr.append (ha : ∀ i, Expr U (fun z => a z i)) (k) : Expr U (fun z => Scalar.append (a z) k) := by
  induction k using Fin.lastCases with
  | last => simpa [Scalar.append] using Expr.const U 0
  | cast i => simpa [Scalar.append] using ha i

theorem Expr.raise (ha : ∀ i, Expr U (fun z => a z i)) (k) : Expr U (fun z => Scalar.raise (a z) k) := by
  induction k using Fin.cases with
  | zero => simpa [Scalar.raise] using Expr.const U 0
  | succ i => simpa [Scalar.raise] using ha i

theorem RealVector.append {a : Coeff m} (ha : RealVector a) : RealVector (Scalar.append a) := by
  intro i
  induction i using Fin.lastCases with
  | last => simp [Scalar.append]
  | cast i => simpa [Scalar.append] using ha i

theorem RealVector.raise {a : Coeff m} (ha : RealVector a) : RealVector (Scalar.raise a) := by
  intro i
  induction i using Fin.cases with
  | zero => simp [Scalar.raise]
  | succ i => simpa [Scalar.raise] using ha i

theorem continuous_append (m : ℕ) : Continuous (@append m) := by
  refine continuous_pi fun i => ?_
  induction i using Fin.lastCases with
  | last => simp only [append,Fin.snoc_last]; exact continuous_const
  | cast i => simp only [append,Fin.snoc_castSucc]; exact continuous_apply i

theorem continuous_raise (m : ℕ) : Continuous (@raise m) := by
  refine continuous_pi fun i => ?_
  induction i using Fin.cases with
  | zero => simp only [raise,Fin.cons_zero]; exact continuous_const
  | succ i => simp only [raise,Fin.cons_succ]; exact continuous_apply i

structure Gain (U : Generic α) where
  cost : ScalarAt α
  expr : Expr U cost
  real : ∀ᶠ z in U.line, conj (cost z) = cost z
  active : ∀ᶠ z in U.base, cost z ≠ 0

def Gain.one (U : Generic α) : Gain U :=
  ⟨fun _ => 1,Expr.const U 1,.of_forall fun _ => map_one _,.of_forall fun _ => one_ne_zero⟩

namespace Field
variable (A : Field U m) (G : Gain U) (γ : ℝ)

def cost : Gain U := ⟨A.gain,A.hg,A.real.mono fun _ h => h.1,A.active⟩

def boost : Field U (m+1) where
  clock := A.clock
  state := A.state
  gain := G.cost
  den z := append (A.den z)
  num z := boosted (A.num z) (A.den z) (A.gain z/G.cost z) (γ/G.cost z)
  hg := G.expr
  hd := Expr.append A.hd
  hn i := ((A.hg.div G.expr).mul (Expr.append A.hn i)).sub
    (((Expr.const U γ).div G.expr).mul (Expr.raise A.hd i))
  real := by
    filter_upwards [G.real,A.real] with z hg h
    refine ⟨hg,fun i => ?_,h.2.2.append⟩
    simp [boosted,hg,h.1,h.2.1.append i,h.2.2.raise i]
  active := G.active

theorem linear_boost {V : α → Plane → Plane} (h : equation V A.clock A.state (A.linear γ) A.valid) :
    (A.boost G γ).trueFor V := by
  refine h.restrict ?_
  filter_upwards [G.active] with z hn t ht
  change poly (append (A.den z)) t ≠ 0 at ht
  rw [eval_append] at ht
  refine ⟨ht,?_⟩
  simp only [linear,value,boost,boosted_eval,eval_append]
  field_simp

variable {A}
def Node.boost (N : Node A) {a b : ℂ}
    (ha : Tendsto (fun z => A.gain z/G.cost z) U.line (𝓝 a))
    (hb : Tendsto (fun z => (γ:ℂ)/G.cost z) U.line (𝓝 b))
    (hn : boosted N.n N.d a b ≠ 0) : Node (A.boost G γ) where
  n := boosted N.n N.d a b
  d := append N.d
  y := N.y
  nonzero := hn
  regular := by rw [eval_append]; exact N.regular
  num_limit := (ha.smul ((continuous_append m).continuousAt.tendsto.comp N.num_limit)).sub
    (hb.smul ((continuous_raise m).continuousAt.tendsto.comp N.den_limit))
  den_limit := (continuous_append m).continuousAt.tendsto.comp N.den_limit
  state_limit := N.state_limit

end Field
end Hilbert16.Interior.Scene


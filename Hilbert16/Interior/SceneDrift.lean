module

public import Hilbert16.Interior.SceneLeading
public import Hilbert16.Interior.SceneLimit

@[expose] public section

/-! # When the moving-center velocity is not negligible -/

noncomputable section
open Set Filter
open scoped Topology ComplexConjugate
namespace Hilbert16.Interior.Scene.Field
open Scalar Dulac

variable {α : Type} {U : Generic α} {m : ℕ} (A : Field U m)
  {b : ScalarAt α} (hb : Expr U b) (hr : ∀ᶠ z in U.line, conj (b z) = b z)
  (hn : ∀ᶠ z in U.base, b z ≠ 0)

def fast : Field U m where
  clock := A.clock
  state := A.state
  gain := A.gain*b
  num z := A.den z + (b z)⁻¹ • A.num z
  den := A.den
  hg := A.hg.mul hb
  hn i := (A.hd i).add (hb.inv.mul (A.hn i))
  hd := A.hd
  real := by
    filter_upwards [A.real,hr] with z h hr
    refine ⟨by simp [h.1,hr],fun i => ?_,h.2.2⟩
    simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,map_mul,map_inv₀,map_add,hr,h.2.1 i,h.2.2 i]
  active := (A.active.and hn).mono fun _ h => mul_ne_zero h.1 h.2

variable {A} {V : α → Plane → Plane}

theorem drift_fast (h : equation V A.clock A.state (A.withDrift b) A.valid) :
    (A.fast hb hr hn).trueFor V := by
  refine h.restrict ?_
  filter_upwards [hn] with z hn' t ht
  refine ⟨ht,?_⟩
  change poly (A.den z) t ≠ 0 at ht
  simp only [fast,value,withDrift,eval_add,eval_smul,Pi.mul_apply]
  field_simp

include hb hr in
theorem Depressed.fast {j : Fin m} (D : A.Depressed j) (hq : ¬ Tendsto b U.line (𝓝 0))
    (h : equation V A.clock A.state (A.withDrift b) A.valid) :
    ∃ (B : Field U m) (N : Node B), B.trueFor V ∧ poly N.n N.y ≠ 0 := by
  obtain ⟨he,t,ht⟩ := reciprocal_limit hq
  let hn := hb.control.lift_ne he
  let B := A.fast hb hr hn
  let n := D.d + t • D.n
  have h₀ : D.n 0 = 0 := D.order.lower 0 (by simp)
  have hp : poly D.d (↑(0:ℝ)) ≠ 0 := by simp [origin,D.denominator]
  have hy : n 0 = 1 := by simp [n,D.denominator,h₀]
  have ha : n ≠ 0 := by intro h; simp [h] at hy
  let N : Node B := ⟨n,D.d,0,ha,hp,D.den_limit.add (ht.smul D.num_limit),D.den_limit,D.state_limit⟩
  exact ⟨B,N,drift_fast hb hr hn h,by simp [N,origin,hy]⟩

end Hilbert16.Interior.Scene.Field


module

public import Hilbert16.Interior.SceneBins

@[expose] public section

/-! # Reduction of any nonvertical polynomial system to regular or annular data -/

noncomputable section
open Set Filter
open scoped Topology ComplexConjugate
namespace Hilbert16.Interior.Scene
open Scalar Dulac

variable {α : Type} (U : Generic α) {m : ℕ} (p : α → Connector.Coeff m)

def horizontal (z : Line α) := Poles.specialize (p z.1) z.2

theorem expr_horizontal (i) : Expr U (fun z => horizontal p z i) := by
  unfold horizontal Poles.specialize
  refine Expr.fun_sum _ fun j => ?_
  have h := (RealExpr.parameter U (fun a => p a (j,i))).expr.mul ((RealExpr.point U).expr.pow j.val)
  exact h.congr (.of_forall fun _ => by simp)

theorem real_horizontal (z : Line α) : RealVector (horizontal p z) := by
  intro i; simp [horizontal,Poles.specialize]

theorem active_horizontal (h : ∀ a, ¬ Poles.Vertical (p a)) : ∀ᶠ z in U.line, horizontal p z ≠ 0 := by
  by_contra hn
  have hh := (Ultrafilter.eventually_not.mpr hn).mono fun _ h => not_not.mp h
  have he (i) := (expr_horizontal U p i).control.lift_zero (hh.mono fun _ h => congrFun h i)
  obtain ⟨I,hI⟩ := U.ribbon (eventually_all.mpr he)
  obtain ⟨⟨a,x⟩,hx⟩ := I.physical.exists
  exact h a (Poles.vertical (I.open' a) ⟨x,hx⟩ (fun t ht => funext (hI a t ht)))

variable (f : α → Connector.Data m)

def originState : Coordinate U :=
  ⟨fun _ => 1,fun _ => 0,RealExpr.const U 1,RealExpr.const U 0,.of_forall fun _ => one_ne_zero⟩

def seed (C : Clock U) {c : RealAt α} (hc : RealExpr U c) : Field U m where
  clock := C
  state := (originState U).transform hc (RealExpr.const U 1) (.of_forall fun _ => one_ne_zero)
  gain z := C.offset z
  num z := shift (horizontal (Prod.snd ∘ f) z) (c z) -
    (dx c z:ℂ) • shift (horizontal (Prod.fst ∘ f) z) (c z)
  den z := shift (horizontal (Prod.fst ∘ f) z) (c z)
  hg := C.expr_offset.expr
  hn i := (Expr.shift (expr_horizontal U _) hc.expr i).sub
    (hc.derivative.expr.mul (Expr.shift (expr_horizontal U _) hc.expr i))
  hd i := Expr.shift (expr_horizontal U _) hc.expr i
  real := .of_forall fun z => by
    have hd := (real_horizontal (Prod.fst ∘ f) z).translate (c z)
    have hn := (real_horizontal (Prod.snd ∘ f) z).translate (c z)
    exact ⟨by simp,fun i => by simp [hd i,hn i],hd⟩
  active := C.valid.mono fun _ h => Complex.ofReal_ne_zero.mpr h

theorem seed_true (C : Clock U) {c : RealAt α} (hc : RealExpr U c) :
    (seed U f C hc).trueFor (Connector.system ∘ f) := by
  let A := seed U f C hc
  have h₁ (z y) : A.state.val z y = y-c z := by
    simp only [A,seed,Coordinate.transform_val,div_one]
    simp only [originState,Coordinate.val,one_mul,add_zero]
  have h₂ : ∀ᶠ z in U.base, ∀ y v, A.state.speed z y v = v.2-v.1*dx c z := by
    filter_upwards [(originState U).transform_speed hc (RealExpr.const U 1) (.of_forall fun _ => one_ne_zero)] with z h y v
    have hv : (originState U).speed z y v = v.2 := by simp [originState,Coordinate.speed,dx]
    simpa only [A,seed,one_mul,hv,show dx (fun _ => 1) z = 0 by simp [dx],zero_mul,add_zero] using h y v
  change A.trueFor _
  filter_upwards [h₂] with z he y hy
  let v := Connector.system (f z.1) (z.2,y)
  have hd : poly (A.den z) (A.state.val z y) = v.1 := by
    rw [h₁]; simp [A,seed,horizontal,poly_shift,Poles.specialized,Connector.system,v]
  have hn : poly (A.num z) (A.state.val z y) = ↑(v.2-dx c z*v.1) := by
    rw [h₁]
    simp only [A,seed,eval_sub,eval_smul]
    simp [horizontal,poly_shift,Poles.specialized,Connector.system,v]
  refine ⟨Complex.ofReal_ne_zero.mp (hd ▸ hy),?_⟩
  change (↑(C.offset z*A.state.speed z y v/v.1):ℂ) = A.value z (A.state.val z y)
  rw [Field.value,hn,hd,he y v,mul_comm v.1]
  simp only [A,seed,Complex.ofReal_div,Complex.ofReal_mul]

theorem classify_system (h : ∀ a, ¬ Poles.Vertical (f a).1) :
    ready U (Connector.system ∘ f) ∨ Nonempty (Monomial U (Connector.system ∘ f)) := by
  obtain ⟨d,hd⟩ := U.direction (fun _ => 0)
  let C : Clock U := ⟨fun _ => 0,d,hd⟩
  obtain ⟨c,hc,he⟩ := pole_center (expr_horizontal U (Prod.fst ∘ f))
    (active_horizontal U (Prod.fst ∘ f) h) (fun x => x.2.2)
  refine (seed U f C hc).classify (seed_true U f C hc) ?_
  simp only [Field.separated,seed,Coordinate.sample,Coordinate.transform_val,div_one]
  simpa only [originState,Coordinate.val,one_mul,add_zero] using he

end Hilbert16.Interior.Scene

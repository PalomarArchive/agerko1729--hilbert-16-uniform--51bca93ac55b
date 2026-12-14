module

public import Hilbert16.Interior.SceneSheet

@[expose] public section

/-! # A rational tilt preserves pole separation and subtracts its logarithmic slope -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Dulac
variable {α : Type} {U : Generic α} {V : α → Plane → Plane} {m : ℕ}

def Scale.tilt {C : Clock U} (D : Clock U) (h : D.nearer C.center) (q : ℚ) : Scale C where
  clock := D
  nearer := h
  radius := ⟨fun _ => 1,q,fun _ => zero_le_one⟩
  positive := D.positive.mono fun _ h => mul_pos zero_lt_one (Real.rpow_pos_of_pos h _)

namespace Field
variable (A : Field U m) (S : Scale A.clock)

theorem bin_speed : ∀ᶠ x in U.tested, ∀ v,
    speed (A.bin S).state.log x v = speed A.state.log x v - S.γ*speed S.clock.log x v := by
  let D := (A.bin S).state
  have hh := U.from_base.eventually (A.state.transform_speed (RealExpr.const U 0) S.expr S.active)
  filter_upwards [hh,D.differential,A.state.differential,D.log_deriv,A.state.log_deriv,S.clock.log_deriv,
    U.from_base.eventually S.rate,U.from_base.eventually S.active,U.from_base.eventually S.clock.valid,A.state.nz]
    with x he hd ha hd' ha' ht hr hs hn hu v
  let z := project x
  have he := he x.2.2 v
  change S.s z*D.speed z x.2.2 v =
    A.state.speed z x.2.2 v-v.1*(dx (fun _ => 0) z+dx S.s z*D.sample x) at he
  rw [show dx (fun _ => 0) z = 0 by simp [dx],zero_add] at he
  have he' : D.speed z x.2.2 v =
      (A.state.speed z x.2.2 v-v.1*(dx S.s z*D.sample x))/S.s z :=
    (eq_div_iff hs).mpr ((mul_comm ..).trans he)
  have hr' : dx S.s z = S.γ*S.s z/S.clock.offset z := (eq_div_iff hn).mpr ((mul_comm ..).trans hr)
  change speed D.log x v = _
  rw [hd'.2,ha'.2,ht.2,hd.2,ha.2,he',hr',show D.sample x = _ from A.bin_state S x]
  unfold z
  field_simp

theorem classify_fixed (h : A.trueFor V) (ha : A.separated) :
    ready U V ∨ ∃ i k, Dominant A.state A.num i ∧ Dominant A.state A.den k := by
  by_cases hn : ∀ᶠ z in U.line, A.num z ≠ 0
  swap
  · exact .inl (.inl (A.zero_case h ha hn))
  rcases split (D := A.state) A.clock A.hn hn with ⟨i,hi⟩|ht
  swap
  · exact .inl (A.comparable h ha ht)
  rcases split (D := A.state) A.clock A.hd (A.active_den ha) with ⟨k,hk⟩|ht
  · exact .inr ⟨i,k,hi,hk⟩
  exact .inl (A.comparable h ha ht)

end Field

theorem separated_seed {d : ℕ} (U : Generic (RegularField d)) :
    ∃ A : Field U d, A.trueFor RegularField.V ∧ A.separated := by
  let f := fun p : RegularField d => data d p.val.1 p.val.2
  have he : Connector.system ∘ f = RegularField.V := funext fun p =>
    data_correct p.property.1 p.property.2.1
  have hn (p) : ¬ Poles.Vertical (f p).1 :=
    Poles.nonvertical p.property.2.2 (fun z => congrArg Prod.fst (congrFun (congrFun he p) z))
  obtain ⟨b,hb⟩ := U.direction (fun _ => 0)
  let C : Clock U := ⟨fun _ => 0,b,hb⟩
  obtain ⟨c,hc,h⟩ := pole_center (expr_horizontal U (Prod.fst ∘ f))
    (active_horizontal U (Prod.fst ∘ f) hn) (fun x => x.2.2)
  refine ⟨seed U f C hc,he ▸ seed_true U f C hc,?_⟩
  simp only [Field.separated,seed,Coordinate.sample,Coordinate.transform_val,div_one]
  simpa only [originState,Coordinate.val,one_mul,add_zero] using h

end Hilbert16.Interior.Scene


module

public import Hilbert16.Reexpansion.PendingCast

@[expose] public section

/-! Coarse field estimates for arbitrary positive moving widths. -/

noncomputable section
open Filter Function Topology
namespace Hilbert16.Reexpansion.External
open Elimination Box
variable {B : Box} {A : B.Axis} {L : HitFloor} {F : B.Scalar} {m : ℕ}

namespace Plan
variable (T : Plan A.rest L) {K : (B.X × A.E) × ℝ → ℝ}
  (C : Coordinate A.rest.ranges K A.t) (j : ℕ) (h : L.Negligible (fun i => K (A.rest.atHit i,A.z i)))
  {ι : Type} {l : Filter ι} {q : ι → ℕ × (T.D.Y × ℝ)} (w : Floor l)

theorem restored (hq : Tendsto q l (T.raised C j h).slices) :
    Tendsto (fun i => K (C.restore (T.heightInput j (q i) (w.r i))) / w.r i ^ j) l (𝓝 0) := by
  refine ((T.step C j h).u_limit.comp hq).congr' ?_
  filter_upwards [(T.input_limit C j h hq w.zero).eventually C.large,w.pos] with i hi hp
  have he : K (C.restore (T.heightInput j (q i) (w.r i))) = w.r i^j*(q i).2.2 :=
    C.apply_restore hi
  rw [he,mul_div_cancel_left₀ _ (pow_ne_zero _ hp.ne')]
  rfl

end Plan

namespace Pending

def simple (C : A.Simple F) (h : L.Negligible (F ∘ B.atHit)) (k : ℕ) : Pending B F L k := by
  have hh : L.Negligible (fun i => A.field F (A.rest.atHit i,A.z i)) :=
    h.congr (Eventually.of_forall fun _ => congrArg F (Prod.ext rfl (A.read_coords _).symm))
  let T := Plan.same A.rest L
  refine ⟨T.raise C k hh,0,Or.inl rfl,0,Floor.negligible_of_zero (Eventually.of_forall fun _ => rfl),?_⟩
  intro ι l q w hq _
  refine (T.restored C k hh w hq).congr' (Eventually.of_forall fun i => ?_)
  exact congrArg (fun z => F z / w.r i^k) (T.raise_value C k hh (q i) (w.r i)).symm

variable (C : A.Contacts F m) (k : ℕ) (hw : L.Negligible (A.w F m))
  (U : Pending A.rest C.H L (k*(2*m.factorial)+1))

set_option maxHeartbeats 600000 in
def coarse : Pending B F L k where
  toPlan := U.toPlan.raise C.chart (k+1) hw
  test := U.test ∘ U.toPlan.projection
  terminal := U.toPlan.terminal C.chart (k+1) hw U.terminal
  power := U.power
  negligible := U.negligible
  estimate := by
    intro ι l q w hq he
    let T := U.toPlan
    let V := T.step C.chart (k+1) hw
    have hp := T.input_limit C.chart (k+1) hw hq w.zero
    let P := C.along (tendsto_fst.comp hp) (C.chart.limit.comp hp)
    have h₁ : w.Within (k+1) P.w :=
      Floor.within_of_ratio (T.restored C.chart (k+1) hw w hq)
    have h₂ : w.Within (k*(2*m.factorial)+1) P.H := by
      have ht := U.estimate (T.drop ∘ q) w (V.lower.comp hq) he
      apply Floor.within_of_ratio (u := 0)
      exact ht.congr' (Eventually.of_forall fun _ => rfl)
    have ht := P.coarse (lt_add_one k) h₁ h₂
    refine ht.congr' (Eventually.of_forall fun i => ?_)
    exact congrArg (fun z => F z / w.r i^k) (T.raise_value C.chart (k+1) hw (q i) (w.r i)).symm

end Pending
end Hilbert16.Reexpansion.External

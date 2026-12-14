module

public import Hilbert16.Insertion.Plan.Horizontal
public import Hilbert16.Insertion.ProgramPlan

@[expose] public section

/-! The centre graph in a regular coordinate moves negligible target values by a negligible amount. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags
variable {B : Box} {L : HitFloor} {A : B.Axis}
  {G : (B.X × A.E) × ℝ → ℝ}

theorem Horizontal.coordinate (C : Coordinate A.rest.ranges G A.t)
    (hh : L.Negligible (fun i => G (A.rest.atHit i,A.z i))) :
    Horizontal L (A.put ∘ C.centre ∘ A.rest.atHit) B.atHit := by
  let t i := C.box.root (A.rest.atHit i,0)
  have hu : ∀ᶠ i in atTop,(A.rest.atHit i,0) ∈ C.U :=
    (A.rest.hits.prodMk tendsto_const_nhds).eventually C.large
  have hy := A.z_limit.eventually (Metric.closedBall_mem_nhds _ C.pos)
  have hm : L.Negligible (fun i => t i - A.z i) := by
    apply hh.of_bigO (Asymptotics.IsBigO.of_bound (2*‖C.inverse‖) ?_)
    filter_upwards [hu,hy] with i hu hy
    have he := C.box.displacement hu hy
    rw [dist_comm,dist_eq_norm,target,sub_zero] at he
    rw [mul_assoc]
    exact he.trans (mul_le_mul_of_nonneg_left (C.inverse.le_opNorm _) zero_le_two)
  refine ⟨.of_forall fun _ => rfl,?_⟩
  let P := A.turn.comp (ContinuousLinearMap.inr ℝ (B.X × A.E) ℝ)
  refine (hm.linear P).congr (.of_forall fun i => ?_)
  have he : A.put (A.rest.atHit i,A.z i) = B.atHit i := Prod.ext rfl (A.read_coords _)
  change _ = A.put (A.rest.atHit i,t i) - B.atHit i
  rw [← he]
  let q := A.rest.atHit i
  change (0,A.e (0,t i - A.z i)) = (q.1,A.origin + A.e (q.2,t i)) - (q.1,A.origin + A.e (q.2,A.z i))
  refine Prod.ext (sub_self _).symm ?_
  change _ = A.origin + A.e (q.2,t i) - (A.origin + A.e (q.2,A.z i))
  rw [add_sub_add_left_eq_sub,← map_sub]
  simp

variable {F : B.Scalar} {m : ℕ}

theorem Horizontal.centre (C : A.Contacts F m) (hh : L.Negligible (A.w F m)) :
    Horizontal L (StateGraph.embed C ∘ A.rest.atHit) B.atHit := coordinate C.chart hh

theorem Horizontal.simple (C : A.Simple F) (hh : L.Negligible (F ∘ B.atHit)) :
    Horizontal L (ZeroGraph.embed C ∘ A.rest.atHit) B.atHit := by
  apply coordinate C
  exact hh.congr (.of_forall fun _ => congrArg F (Prod.ext rfl (A.read_coords _).symm))

end Hilbert16.Insertion

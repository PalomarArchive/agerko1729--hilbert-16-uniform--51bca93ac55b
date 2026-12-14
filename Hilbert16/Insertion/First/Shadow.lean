module

public import Hilbert16.Insertion.First.Cursor
public import Hilbert16.Insertion.Ordered

@[expose] public section

/-! On the shadow of each anchor the reference replay
reduces to a linear pullback of the lower chart. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion

namespace Workspace.Setup.Cursor
variable {K : GraphRules} {X B Y : Vertex K} {S : X.fields} {U : B.fields} {L : HitFloor}
    {v : View X S B L U} {M : v.W.Setup Y} (Q : M.Cursor B.box.Y)

abbrev old := B.native.symm.toContinuousLinearMap.comp Q.param
abbrev originalAxis := (ContinuousLinearMap.fst ℝ B.box.Y M.Extra).comp Q.ordinary.toContinuousLinearMap

theorem old_snd (a) : Q.old (0,a) = (0,Q.originalAxis a) := by
  change (B.graph.free.symm (M.free (Q.first 0)),_) = _
  rw [map_zero,map_zero,map_zero]
  rfl

variable {ξ : ℕ → Y.points} {x : ℕ → B.points}
    (he : M.project ∘ ξ =ᶠ[atTop] v.W.trace v.states ∘ B.native ∘ x)
    (hx : Tendsto x atTop B.box.ranges)
include he

theorem old_eq : Q.old ∘ Q.shadow (B.native ∘ x) ξ =ᶠ[atTop] x := by
  filter_upwards [Q.matching v.states (B.native ∘ x) ξ he] with i hi
  exact (congrArg B.native.symm hi).trans (B.native.symm_apply_apply _)

include hx
theorem old_near : ∀ᶠ i in atTop, M.project ∘ Q.ref v.states =ᶠ[𝓝 (Q.shadow (B.native ∘ x) ξ i)] v.p ∘ Q.old := by
  have ht := hx.congr' (Q.old_eq he).symm
  rw [Q.proj_ref]
  filter_upwards [ht.eventually (eventually_bind.mp v.states_eq)] with i hi
  filter_upwards [(Q.old.continuous.tendsto _).eventually hi] with z hz
  exact (congrArg (v.W.trace v.states) (B.native.apply_symm_apply _).symm).trans hz

theorem old_line {f : v.W.Inputs → ℝ} {g : B.box.Scalar} (hg : f ∘ v.p =ᶠ[B.box.nearby] g)
    (a : Q.Z.box.Y) : ∀ᶠ i in atTop,
    (fun t : ℝ => (f ∘ M.project ∘ Q.ref v.states) (Q.shadow (B.native ∘ x) ξ i + t • (0,a))) =ᶠ[𝓝 0]
      fun t => g (x i + t • (0,Q.originalAxis a)) := by
  have ht := hx.congr' (Q.old_eq he).symm
  filter_upwards [Q.old_eq he,Q.old_near he hx,ht.eventually (eventually_bind.mp hg)] with i hi hj hk
  let z := Q.shadow (B.native ∘ x) ξ i
  have hy : Tendsto (fun t : ℝ => z + t • (0,a)) (𝓝 0) (𝓝 z) := by
    simpa using (tendsto_const_nhds (x := z)).add ((tendsto_id (x := 𝓝 (0:ℝ))).smul_const ((0,a) : Q.Z.points))
  filter_upwards [hy.eventually hj,((Q.old.continuous.tendsto z).comp hy).eventually hk] with t hj hk
  have hs : Q.old (z + t • (0,a)) = x i + t • (0,Q.originalAxis a) := by
    rw [map_add,map_smul,Q.old_snd,show Q.old z = _ from hi]
  exact (congrArg f hj).trans (hk.trans (congrArg g hs))

theorem transfer {f : v.W.Inputs → ℝ} {g : B.box.Scalar} {G : B.box.Y → ℝ} {u : Q.Z.box.Scalar}
    {N : HitFloor} (hg : f ∘ v.p =ᶠ[B.box.nearby] g) (hl : B.box.Limits g G) (hu : JetTest.Smooth Q.Z.box u)
    (hj : ∀ k,∃ b > 0, Implicit.Jets atTop (clock N) b Q.Z.box.atHit (Q.shadow (B.native ∘ x) ξ) k u
      (f ∘ M.project ∘ Q.ref v.states)) :
    JetTest.Ordinary Q.Z.box u (JetTest.transferred Q.originalAxis G) :=
  JetTest.ordinary_of_affine_jets Q.originalAxis (time N) hl hx hu (Q.old_line he hx hg) hj

end Workspace.Setup.Cursor
end Hilbert16.Insertion


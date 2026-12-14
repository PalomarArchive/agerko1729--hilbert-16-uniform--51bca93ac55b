module

public import Hilbert16.Insertion.Plan.Inherits

@[expose] public section

/-! # Recovering tangent directions from the kernel of the Jacobian -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {B X Y : Vertex K} {S : B.fields} {U : X.fields} {L : HitFloor}
namespace View
variable {Z : Vertex K} {σ : ℕ → ℕ} {T : Y.fields} {A : Z.fields} {J N : HitFloor}
  {g : Y.points → X.points} {q : Z.points → Y.points}
  {u : View B S X L U} {v : View B S Y J T} {w : View B S Z N A}
  {hb : Core B.box.ranges B.graph.state} {hs : ∀ f ∈ S, Core B.box.ranges f}

namespace Surface
variable {s : u.Surface} {t : v.Surface} {r : w.Surface}
variable (s)

def recoverD (u : View B S X L U) : u.W.Inputs →L[ℝ] X.points :=
  X.graph.free.symm.toContinuousLinearMap.prodMap u.recover

theorem kernel : ∀ᶠ z in X.box.ranges, ∀ a, fderiv ℝ s.F (u.p z) a=0 → fderiv ℝ u.p z (recoverD u a) = a := by
  filter_upwards [s.flat,s.tangent,u.tangent] with z hz ht hu
  have h₁ (a) : recoverD u (fderiv ℝ u.p z a) = a :=
    Prod.ext ((congrArg X.graph.free.symm (hu a).1).trans (X.graph.free.symm_apply_apply _)) (hu a).2
  have h₂ (a) : recoverD u (s.normal z a) = 0 := Prod.ext (map_zero X.graph.free.symm) (ht a).1
  let I := s.matrix (recoverD u) (u.p z)
  have hf : Surjective I := by
    rintro ⟨a,b⟩
    refine ⟨fderiv ℝ u.p z a+s.normal z b,?_⟩
    change (recoverD u _,fderiv ℝ s.F (u.p z) _) = _
    rw [map_add,map_add,h₁,h₂,hz,add_zero,zero_add]
    exact Prod.ext rfl (ht b).2
  have hd : Module.finrank ℝ u.W.Inputs = Module.finrank ℝ (X.points × s.E) := by rw [s.rank,Module.finrank_prod (M:=X.points)]
  have he := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd (f:=I.toLinearMap)).mpr hf
  exact fun a ha => he (Prod.ext (h₁ _) ((hz _).trans ha.symm))

namespace Inherits
variable {s} (a : s.Inherits t g)

def prior := (ContinuousLinearMap.fst ℝ s.E a.More).comp a.rows.toContinuousLinearMap
def added := (ContinuousLinearMap.snd ℝ s.E a.More).comp a.rows.toContinuousLinearMap

theorem prior_diff {z : v.W.Inputs} (ht : DifferentiableAt ℝ t.F z)
    (hs : DifferentiableAt ℝ s.F (a.project.proj.drop z)) (w : v.W.Inputs) :
    a.prior (fderiv ℝ t.F z w) = fderiv ℝ s.F (a.project.proj.drop z) (a.project.proj.drop w) := by
  have h : a.prior ∘ t.F = s.F ∘ a.project.proj.drop := funext a.old
  have he := congrArg (fun f => fderiv ℝ f z w) h
  rw [fderiv_comp z a.prior.differentiableAt ht,a.prior.fderiv,
    fderiv_comp z hs a.project.proj.drop.differentiableAt,a.project.proj.drop.fderiv] at he
  exact he

end Inherits
end Surface
end View
end Hilbert16.Insertion

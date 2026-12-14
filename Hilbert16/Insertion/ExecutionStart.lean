module

public import Hilbert16.Insertion.Execution

@[expose] public section

/-! The initial affine parameterisation and changes of germs at
the reference points. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {V E : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Workspace.Setup
variable {K : GraphRules} {B Y : Vertex K} {α : Type} {D : System α} {W : Workspace B D}
  (M : W.Setup Y) (N : HitFloor) (ξ : ℕ → Y.points) (F : W.Inputs → E) (G : Y.points → E) (U : Y.fields)
variable {M N ξ F G U} {p q : X D.f × V → W.Ord} {x y : ℕ → X D.f × V} {b c : ℝ}

theorem initial_ref (M : W.Setup Y) (e : V ≃L[ℝ] W.Ord) : (M.initial e).ref (e ∘ Prod.snd) = id := by
  funext z
  refine Prod.ext rfl ?_
  change M.ordinary.symm (e (e.symm (M.ordinary z.2).1),(M.ordinary z.2).2) = z.2
  rw [e.apply_symm_apply]
  exact M.ordinary.symm_apply_apply _

theorem Matches.start (h : M.Matches N ξ F G U b) (e : V ≃L[ℝ] W.Ord)
    (hx : M.project ∘ ξ =ᶠ[atTop] W.trace (e ∘ Prod.snd) ∘ x) :
    Nonempty (M.Execution N ξ G U (e ∘ Prod.snd) x b) := by
  let Q := M.initial e
  have hy := Q.aligned _ _ _ hx
  rw [M.initial_ref e] at hy
  change Q.shadow x ξ =ᶠ[atTop] ξ at hy
  refine ⟨Q,Program.evaluate _ _ _ _ ?_,h.near.congr (hy.symm.sub (EventuallyEq.rfl (f := Y.box.atHit))),?_,?_⟩
  · rintro _ ⟨_,hf,rfl⟩; exact .input hf
  · rw [← e.toLinearEquiv.finrank_eq]; exact Nat.le_add_right _ _
  intro H _ _ f g c k _ hg
  rw [M.initial_ref e]
  exact jets_points hg hy.symm .rfl

theorem Execution.germ (s : M.Execution N ξ G U p x b)
    (hx : M.project ∘ ξ =ᶠ[atTop] W.trace p ∘ x) (he : Implicit.NearEq atTop x p q) (hy : x =ᶠ[atTop] y) :
    Nonempty (M.Execution N ξ G U q y b) := by
  have ht : s.Q.shadow x ξ =ᶠ[atTop] s.Q.shadow y ξ :=
    hy.mono fun i hi => by unfold Cursor.shadow; rw [hi]
  refine ⟨s.Q,s.path,s.near.congr (ht.sub .rfl),s.rows,?_⟩
  intro H _ _ f g c k hc hg
  have h : Implicit.NearEq atTop (s.Q.shadow x ξ) (f ∘ s.Q.ref p) (f ∘ s.Q.ref q) := by
    filter_upwards [he,s.Q.matching p x ξ hx] with i hi hj
    change s.Q.param (s.Q.shadow x ξ i) = x i at hj
    rw [← hj] at hi
    filter_upwards [(s.Q.param.continuous.tendsto _).eventually hi] with z hz
    unfold comp Cursor.ref
    rw [hz]
  exact jets_points ((s.pull hc hg).congr h (Eventually.of_forall fun _ => .rfl)) ht .rfl

end Workspace.Setup

end Hilbert16.Insertion

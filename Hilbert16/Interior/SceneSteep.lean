module

public import Hilbert16.Interior.SceneHighCorrection

@[expose] public section

/-! # A diverging annular slope with pure time gain gives rule H -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Dulac Diagonal
variable {d : ℕ} {U : Generic (RegularField d)} (A : Sheet U)

namespace Split
open Hilbert16.Interior.Scene.Affine

theorem additive (hl : A.l = 0) (hk : A.k ≠ 0) (ht : Tendsto A.price U.tested (𝓝 0)) :
    Nonempty (High.Data U) := by
  obtain ⟨D⟩ : Nonempty (D₁ A) := Diagonal.correction _ _ (A.analytic.inv A.active) (inv_ne_zero A.active)
  obtain ⟨G⟩ := record A D hl hk ht
  have hs := A.smooth.mono fun _ h => h.2
  obtain ⟨b,H⟩ := G.frame A.swap.frame hs
  let s := High.normed (u A) (-A.k)
  let z := High.normed (β A) (-A.k)
  let a := fun p => slide s z (target A p) (-Real.log (G.k p))
  have he : ∀ᶠ x in U.tested, Affine.current s (r A) z (a x.1) (A.t x) (Real.log (G.w x)) =
      shift A D (current A x) := by
    filter_upwards [G.positive] with x hx
    exact (High.powers (u A) (r A) (β A) (target A x.1) (-A.k) G.active (G.k x.1) (A.t x) (time A D x) hx).trans
      (shifted A D x)
  have hr (i) : r A i ≠ 0 := by by_cases h : A.r i = 0 <;> simp [r,h]
  refine ⟨⟨A.t,G.w,b,H,(A.smooth.and (G.jacobian hs)).mono (fun _ h => ⟨h.1.1,h.2.1⟩),
    A.Q,A.n,A.n,a,s,r A,z,A.point,(shift_limit A D).congr' (he.mono fun _ h => h.symm),
    G.e,G.γ,G.pos,G.inv_limit,G.limit,(fun i => div_ne_zero (slow A i) G.active),hr,
    high A D G,analytic_high A D G,?_⟩⟩
  filter_upwards [he,high_motion A D G hl] with x he hm
  rw [he]
  exact hm

end Split

theorem Sheet.shallow (hl : A.l = 0) (hk : A.k ≠ 0) (ht : Tendsto A.price U.tested (𝓝 0)) : covered U :=
  (Split.additive A hl hk ht).some.covered

theorem Sheet.small (ht : Tendsto A.price U.tested (𝓝 0)) : covered U := by
  by_cases h : A.l = 0
  · by_cases h' : A.k = 0
    · exact A.flat_small h h' ht
    exact A.shallow h h' ht
  exact A.tiny h ht

theorem Sheet.steep (ht : Tendsto (fun x => (A.price x)⁻¹) U.tested (𝓝 0)) : covered U :=
  A.swap.small (ht.congr' (.of_forall fun x => (A.swap_price x).symm))

end Hilbert16.Interior.Scene


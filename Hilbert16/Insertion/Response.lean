module

public import Hilbert16.Insertion.Displacement

@[expose] public section

/-!
# One-sided stability of all moderate nodes

No bound on faster nodes or on the scales at the new
point is assumed. The independent displacement can
include changes in both free and ordinary coordinates.
-/

noncomputable section
open Function Set Filter Topology Asymptotics
open scoped Classical
namespace Hilbert16.Insertion
open Flags Elimination
variable {ι : Type*} {l : Filter ι} {L : Floor l}

theorem combination {τ : Type*} [Fintype τ] {u v : τ → ι → ℝ} (a : τ → ℝ)
    (h : ∀ j, a j ≠ 0 → L.Negligible (fun i => v j i - u j i)) :
    L.Negligible (fun i => (∑ j, a j * v j i) - (∑ j, a j * u j i)) := by
  simp only [← Finset.sum_sub_distrib,← mul_sub]
  refine Floor.negligible_sum _ fun j _ => ?_
  by_cases hj : a j = 0
  · exact Floor.negligible_of_zero (Eventually.of_forall fun _ => by rw [hj,zero_mul])
  exact (h j hj).product (Floor.moderate_const (a j))
    (Eventually.of_forall fun _ => by rw [norm_mul,mul_comm])

namespace System
variable {α : Type} (D : System α) {p q : ι → Space D.f} {b : Y D.f}
  (hp : Tendsto p l (D.box.free ×ˢ 𝓝 b)) (h : L.Negligible (fun i => q i - p i))

include hp in
theorem before {j k : Fin (D.n+1)} (hjk : j < k) : (D.node j ∘ p) =o[l] (D.node k ∘ p) := by
  have he := (D.W.separated b _ _ (Fin.rev_lt_rev.mpr hjk)).comp_tendsto hp
  change (D.node j.rev.rev ∘ p) =o[l] (D.node k.rev.rev ∘ p) at he
  rwa [Fin.rev_rev,Fin.rev_rev] at he

include h in
theorem background_error (j) : L.Negligible (fun i => D.bg j (q i).2 - D.bg j (p i).2) := by
  let e := (D.affine_bg j).choose.comp (ContinuousLinearMap.snd ℝ (X D.f) (Y D.f))
  refine (h.linear e).congr (Eventually.of_forall fun i => ?_)
  simp only [comp_apply,map_sub,bg,add_sub_add_right_eq_sub]
  rfl

structure Ordered (p : ι → Space D.f) (l : Filter ι) : Prop where
  grows : ∀ j, Tendsto (D.node j ∘ p) l atTop
  less : ∀ {j k}, j < k → (D.node j ∘ p) =o[l] (D.node k ∘ p)

include hp in
theorem ordered : D.Ordered p l := by
  refine ⟨fun j => ?_,D.before hp⟩
  have he := (D.W.grows b j.rev).comp hp
  change Tendsto (D.node j.rev.rev ∘ p) l atTop at he
  rwa [Fin.rev_rev] at he

include h in
theorem node_error (ho : D.Ordered p l) (j : Fin (D.n+1)) (hm : L.Moderate (D.node j ∘ p)) :
    L.Negligible (fun i => D.node j (q i) - D.node j (p i)) := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    by_cases hj : D.M.dep j
    · let f := fun z : Space D.f => (∑ k, D.M.coeff j k * D.node k z) + D.bg j z.2
      have hf : D.node j = Real.exp ∘ f := funext (D.dependent hj)
      have hk (k) (hc : D.M.coeff j k ≠ 0) : L.Negligible (fun i => D.node k (q i) - D.node k (p i)) := by
        have hl := (D.M.coeff_le_child hc).trans_lt (D.M.child_lt hj)
        exact ih k hl (hm.of_bigO (ho.less hl).isBigO)
      have he : L.Negligible (fun i => f (q i) - f (p i)) :=
        ((combination _ hk).add (D.background_error h j)).congr (Eventually.of_forall fun _ => by dsimp [f]; abel)
      rw [hf] at hm ⊢
      exact he.exp_error hm
    rw [D.free_node hj]
    exact (h.linear (freeCoord D.f (D.index hj))).congr (Eventually.of_forall fun _ => map_sub _ _ _)

end System
end Hilbert16.Insertion

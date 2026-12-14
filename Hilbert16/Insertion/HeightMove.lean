module

public import Hilbert16.Insertion.Vicinity

@[expose] public section

/-! Moving between the two free inputs costs at most one exponential. -/

noncomputable section
open Function Set Filter Topology Asymptotics
namespace Hilbert16.Insertion
open Flags Elimination
variable {ι : Type*} {l : Filter ι} {u v : ι → ℝ}

structure CloseScale (l : Filter ι) (u v : ι → ℝ) : Prop where
  grows : Tendsto u l atTop
  other : Tendsto v l atTop
  near : ∀ᶠ i in l, |u i - v i| ≤ 1

namespace CloseScale
variable (S : CloseScale l u v)
include S

theorem symm : CloseScale l v u := ⟨S.other,S.grows,S.near.mono fun _ h => (abs_sub_comm _ _).le.trans h⟩

theorem below : Below l u v := by
  refine ⟨1,S.near.mono fun i hi => ?_⟩
  change u i ≤ Real.exp (v i)
  linarith only [(abs_le.mp hi).2,Real.add_one_le_exp (v i)]

theorem bound : u =O[l] v := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [S.near,S.grows.eventually_gt_atTop 0,S.other.eventually_gt_atTop 1] with i hi hu hv
  rw [Real.norm_of_nonneg hu.le,Real.norm_of_nonneg (zero_lt_one.trans hv).le]
  linarith only [(abs_le.mp hi).2,hv]

theorem logarithm : log u =O[l] log v := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [S.near,S.grows.eventually_gt_atTop 1,S.other.eventually_gt_atTop 2] with i hi hu hv
  have hh : u i ≤ v i ^ 2 := by nlinarith only [(abs_le.mp hi).2,hv]
  have ht := Real.log_le_log (zero_lt_one.trans hu) hh
  rw [Real.log_pow] at ht
  simp only [comp_apply,Real.norm_of_nonneg (Real.log_pos hu).le,
    Real.norm_of_nonneg (Real.log_pos (by linarith : 1 < v i)).le]
  exact ht

end CloseScale

namespace System.Vicinity
variable {α β : Type} {D : System α} {a : β → α} {k : Filter β}
  (U : D.Vicinity (read D.f ∘ a) k) {i : Fin (D.n+1)}

theorem free_close (hi : ¬ D.M.dep i) :
    CloseScale k (D.M.scale i ∘ a) (D.M.scale i ∘ D.x ∘ U.σ) := by
  have hu := U.ordered.grows i
  rw [D.free_node hi] at hu
  refine ⟨hu,(D.M.grows i).comp (tendsto_map.comp U.far),?_⟩
  have ht := tendsto_pi_nhds.mp U.drift (D.index hi)
  have he : Tendsto (fun t => |D.M.scale i (a t) - D.M.scale i (D.x (U.σ t))|) k (𝓝 0) :=
    by have hx := ht.abs; rw [Pi.zero_apply,abs_zero] at hx; exact hx
  exact he.eventually (eventually_le_nhds zero_lt_one)

end System.Vicinity
end Hilbert16.Insertion

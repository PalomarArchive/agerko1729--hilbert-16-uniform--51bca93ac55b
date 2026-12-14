module

public import Hilbert16.Insertion.Negligible

@[expose] public section

/-!
# Scale separation after calibration

Small changes of free inputs may give very large changes
of dependent scales. Absorb the free changes as bounded
additions to the triangular backgrounds. The perturbed
ray then gives the exact new dependent scales.
-/

noncomputable section
open Function Set Filter Topology Asymptotics
open scoped Classical
namespace Hilbert16.Insertion.System
open Flags Elimination
variable {α ι : Type} (D : System α) (q : ι → Space D.f) (l : Filter ι)

structure Vicinity where
  σ : ι → ℕ
  far : Tendsto σ l atTop
  c : Y D.f
  snd : Tendsto (Prod.snd ∘ q) l (𝓝 c)
  drift : Tendsto (fun i => (q i).1 - D.box.x (σ i)) l (𝓝 0)

namespace Vicinity
variable {D q l} (U : D.Vicinity q l)

def change (j : Fin (D.n+1)) (i : ι) := if D.M.dep j then 0 else D.node j (q i) - D.M.scale j (D.x (U.σ i))

theorem change_zero (j) : Tendsto (U.change j) l (𝓝 0) := by
  by_cases hj : D.M.dep j
  · exact tendsto_const_nhds.congr' (Eventually.of_forall fun i => (ite_eq_left hj).symm)
  have ht := tendsto_pi_nhds.mp U.drift (D.index hj)
  refine ht.congr' (Eventually.of_forall fun i => ?_)
  rw [change,ite_eq_right hj,D.free_node hj]
  rfl

def tilted (j : Fin (D.n+1)) (i : ι) := D.bg j (q i).2 + ∑ k, D.M.coeff j k * U.change k i

theorem bounded (j) (_h : D.M.dep j) : U.tilted j =O[l] fun _ => (1:ℝ) := by
  have ht := ((D.bg_analytic j _).continuousAt.tendsto.comp U.snd).add
    (tendsto_finsetSum Finset.univ (fun k _ => (U.change_zero k).const_mul (D.M.coeff j k)))
  exact isBigO_const_of_tendsto ht one_ne_zero

def ray := D.M.perturb (tendsto_map.comp U.far) U.tilted U.bounded

theorem restore (j : Fin (D.n+1)) : ∀ᶠ i in l, U.ray.Z j i + U.change j i = D.node j (q i) := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    by_cases hj : D.M.dep j
    · have ht : ∀ᶠ i in l, ∀ k, k < j → U.ray.Z k i + U.change k i = D.node k (q i) := by
        refine eventually_all.mpr fun k => ?_
        by_cases hh : k < j
        · exact (ih k hh).mono fun _ he _ => he
        exact Eventually.of_forall fun _ hn => (hh hn).elim
      filter_upwards [ht] with i hi
      have he := congrFun (U.ray.eq_dep hj) i
      simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at he
      have hh : (∑ k, D.M.coeff j k * U.ray.Z k i) + (∑ k, D.M.coeff j k * U.change k i) =
          ∑ k, D.M.coeff j k * D.node k (q i) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hc : D.M.coeff j k = 0
        · simp [hc]
        rw [← mul_add,hi _ ((D.M.coeff_le_child hc).trans_lt (D.M.child_lt hj))]
      rw [change,ite_eq_left hj,add_zero,D.dependent hj]
      apply congrArg Real.exp
      rw [he]
      change _ + (D.bg j _ + ∑ k, D.M.coeff j k * U.change k i) = _
      rw [add_comm (D.bg j _),← add_assoc,hh]
    filter_upwards [D.M.perturb_free (tendsto_map.comp U.far) U.tilted U.bounded hj] with i hi
    change U.ray.Z j i = D.M.scale j (D.x (U.σ i)) at hi
    rw [change,ite_eq_right hj,hi,add_sub_cancel]

theorem remainder (j) : ((D.node j ∘ q) - (1:ℝ) • U.ray.Z j) =o[l] U.ray.Z j := by
  have ht := littleO_of_bounded (isBigO_const_of_tendsto (U.change_zero j) one_ne_zero) (U.ray.Z_grows j)
  refine ht.congr' ?_ .rfl
  filter_upwards [U.restore j] with i hi
  simp only [Pi.sub_apply,comp_apply,one_smul,← hi,add_sub_cancel_left]

include U in
theorem ordered : D.Ordered q l := by
  refine ⟨fun j => grows_of_remainder (U.ray.Z_grows j) one_pos (U.remainder j),fun {j k} hjk => ?_⟩
  exact ((bound_of_remainder (U.remainder j)).trans_isLittleO (U.ray.Z_separated hjk)).trans_isBigO
    (controls_of_remainder one_pos (U.ray.Z_grows k) (U.remainder k)).2

end Vicinity
end Hilbert16.Insertion.System

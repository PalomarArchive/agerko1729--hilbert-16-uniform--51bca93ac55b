module

public import Hilbert16.Insertion.UnscaledTower
public import Hilbert16.Insertion.RebuildError

@[expose] public section

/-! After prescribing the pivot by a width times a bounded parameter,
a fixed Taylor depth controls derivatives of every order. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Implicit Reexpansion
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ι : Type*} {l : Filter ι} {x : ι → V} {U : ι → ℝ} {f g : V → ℝ} {k : ℕ} {a b : ℝ}

variable {B : Box} {F : B.Scalar} {A : B.Axis} {m : ℕ} (C : A.Contacts F m) {u : B.Scalar}
  (hp : Core B.ranges (pivot C)) (hf : Core B.ranges u)
include hp hf
theorem core_iterate (j : ℕ) : Core B.ranges (iterate C u j) := by
  let S : Set B.Scalar := {v | Core B.ranges v}
  exact (Unscaled.tower C (S := S) (.input hp) (fun _ h => h) (.input hf) j).core (fun _ h => h)

variable (L : Floor l) {p : V → B.X × B.Y} (hx : Tendsto (p ∘ x) l B.ranges)
    (hd : NearDiff l x p) (ht : JetRate l (clock L) x 0 k 0 (fderiv ℝ p))
    (hw : JetRate l (clock L) x 0 k 1 (pivot C ∘ p))
include hx hd ht hw

theorem next_rate (n : ℕ) :
    JetRate l (clock L) x 0 k n ((rebuild C u (n+1) - rebuild C u n) ∘ p) := by
  have hu := time L
  have hg := rate_comp hu hd ht ((core_iterate C hp hf n).rate hx hu)
  have he := Reexpansion.power hu (hw.neg hu) n
  let T := ContinuousLinearMap.mul ℝ ℝ
  have hj := (he.bilin (JetRate.const hu (n.factorial:ℝ)⁻¹) hu T).bilin hg hu T
  rw [mul_one,add_zero,add_zero] at hj
  refine hj.congr (Eventually.of_forall fun _ => Eventually.of_forall fun z => ?_)
  change (-pivot C (p z))^n * _ * iterate C u n (p z) = rebuild C u (n+1) (p z) - rebuild C u n (p z)
  rw [rebuild,rebuild,Finset.sum_range_succ,add_sub_cancel_left,div_eq_mul_inv]

theorem fixed_rate {M : ℝ} (hm : ∀ᶠ i in l, |pivot C (p (x i))| ≤ M * L.r i) (n : ℕ) :
    JetRate l (clock L) x 0 k n ((u ∘ freeze C - rebuild C u n) ∘ p) := by
  have he (j : ℕ) : JetRate l (clock L) x 0 k n ((rebuild C u (n+j) - rebuild C u n) ∘ p) := by
    induction j with
    | zero => rw [add_zero,sub_self]; exact JetRate.zero
    | succ j ih =>
      have hg := (next_rate C hp hf L hx hd ht hw (n+j)).weaken (show (n:ℝ) ≤ ↑(n+j) by exact_mod_cast Nat.le_add_right n j)
      exact (hg.add ih (time L)).congr (Eventually.of_forall fun _ => Eventually.of_forall fun _ => sub_add_sub_cancel _ _ _)
  have hg := rate_comp (time L) hd ht (rebuild_error C L hp hf hx hm (n+k) k)
  rw [Nat.cast_add,add_sub_cancel_right] at hg
  exact (hg.add (he k) (time L)).congr (Eventually.of_forall fun _ => Eventually.of_forall fun _ => sub_add_sub_cancel _ _ _)

end Hilbert16.Insertion

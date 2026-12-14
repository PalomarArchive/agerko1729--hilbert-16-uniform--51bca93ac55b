module

public import Hilbert16.Insertion.DepthRate
public import Hilbert16.Insertion.NormalizedJets

@[expose] public section

/-! The derivative tower of a positive width retains its positive
rate. This gives relative control of its Taylor polynomial. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Implicit Reexpansion
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ι : Type*} {l : Filter ι} {x : ι → V} {U : ι → ℝ} {f g : V → ℝ} {k : ℕ} {a b : ℝ}

variable {B : Box} {F : B.Scalar} {A : B.Axis} {m : ℕ} (C : A.Contacts F m) {u : B.Scalar}
  (hp : Core B.ranges (pivot C))
  {p : V → B.X × B.Y} (hx : Tendsto (p ∘ x) l B.ranges)

variable (hu : Tendsto U l atTop) (hf : ∀ j, JetRate l U (p ∘ x) 0 j a u)
include hp hx hu hf

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem iterate_rate (n : ℕ) : JetRate l U (p ∘ x) 0 k a (iterate C u n) := by
  let S : Set B.Scalar := {v | Core B.ranges v}
  have hj := (Unscaled.inv_jacobian C (S := S) (.input hp) (fun _ h => h)).core (fun _ h => h)
  induction n generalizing k with
  | zero => exact hf k
  | succ n ih =>
    have hd := (ih (k := k+1)).2.2
    rw [sub_zero] at hd
    have he := (hd.linear hu (ContinuousLinearMap.apply ℝ ℝ (0,A.dir))).bilin (hj.rate hx hu) hu (ContinuousLinearMap.mul ℝ ℝ)
    rw [add_zero] at he
    rw [iterate,div_eq_mul_inv]
    exact he

variable (hd : NearDiff l x p) (ht : JetRate l U x 0 k 0 (fderiv ℝ p))
    (hw : JetRate l U x 0 k 1 (pivot C ∘ p))
include hd ht hw

theorem relative_rebuild (n : ℕ) :
    JetRate l U x 0 k (a+1) ((rebuild C u (n+1) - u) ∘ p) := by
  induction n with
  | zero =>
    have he : rebuild C u (0+1) = u := funext fun z => by simp [rebuild,iterate]
    rw [he,sub_self]
    exact JetRate.zero
  | succ n ih =>
    have hg := rate_comp hu hd ht (iterate_rate C hp hx hu hf (n+1))
    have he := Reexpansion.power hu (hw.neg hu) (n+1)
    let T := ContinuousLinearMap.mul ℝ ℝ
    have hj := (he.bilin (JetRate.const hu ((n+1).factorial:ℝ)⁻¹) hu T).bilin hg hu T
    rw [mul_one,add_zero] at hj
    have ha : a+1 ≤ ↑(n+1) + a := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
    refine (ih.add (hj.weaken ha) hu).congr (Eventually.of_forall fun _ => Eventually.of_forall fun z => ?_)
    change rebuild C u (n+1) (p z) - u (p z) + (-pivot C (p z))^(n+1) * _ * iterate C u (n+1) (p z) =
      rebuild C u (n+1+1) (p z) - u (p z)
    conv_rhs => rw [rebuild,Finset.sum_range_succ]
    simp only [rebuild,div_eq_mul_inv]
    abel

end Hilbert16.Insertion

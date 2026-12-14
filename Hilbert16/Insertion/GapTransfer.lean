module

public import Hilbert16.Insertion.PairInverse

@[expose] public section

/-! Transporting a bound from known jets to a neighbouring calculation. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Implicit
variable {V E F G : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {ι : Type*} {l : Filter ι} {x y : ι → V} {U : ι → ℝ} {k : ℕ} {a b c d : ℝ}

variable {f g h : V → E} {z : ι → V}
namespace JetGap
theorem symm (hh : JetGap l U x y k b f g) : JetGap l U y x k b g f := by
  induction k generalizing E with
  | zero => exact hh.value.neg.congr (Eventually.of_forall fun _ => neg_sub _ _)
  | succ k ih => exact ⟨(ih hh.lower).value,ih hh.2⟩

theorem trans (hh : JetGap l U x y k b f g) (ht : JetGap l U y z k b g h) (hu : Tendsto U l atTop) :
    JetGap l U x z k b f h := by
  induction k generalizing E with
  | zero => exact (hh.value.add ht.value hu).congr (Eventually.of_forall fun _ => sub_add_sub_cancel _ _ _)
  | succ k ih => exact ⟨(ih hh.lower ht.lower).value,ih hh.2 ht.2⟩

theorem transfer (hg : JetGap l U x y k b f g) (hu : Tendsto U l atTop) (ha : a ≤ b)
    (ht : JetRate l U x 0 k a f) (hd : JetRate l U y 0 k c g) :
    JetRate l U y 0 k a g := by
  induction k generalizing E with
  | zero => exact ((hg.symm.value.weaken ha).add ht.value hu).congr (Eventually.of_forall fun _ => sub_add_cancel _ _)
  | succ k ih =>
    refine ⟨(ih hg.lower ht.lower hd.lower).value,hd.2.1,?_⟩
    rw [sub_zero]
    exact ih hg.2 (by simpa only [sub_zero] using ht.2.2) (by simpa only [sub_zero] using hd.2.2)

theorem pair (hg : JetGap l U x y k b f g) (hu : Tendsto U l atTop) (ha : a ≤ b)
    (ht : JetRate l U x 0 k a f) (hd : JetRate l U y 0 k c g) :
    PairRate l U x y k a (b-a) f g :=
  ⟨ht,hg.transfer hu ha ht hd,hg.weaken (by linarith)⟩

end JetGap

namespace PairRate
theorem symm (hh : PairRate l U x y k a b f g) : PairRate l U y x k a b g f :=
  ⟨hh.right,hh.left,hh.gap.symm⟩

theorem of_jets (hh : Jets l U b x y k f g) : PairRate l U x y k 0 b f g := by
  have hr : JetRate l U y 0 k 0 g := by
    induction k generalizing E with
    | zero => exact hh.value.right
    | succ k ih => exact ⟨hh.1.right,hh.2.2.1,by rw [sub_zero]; exact ih hh.2.2.2⟩
  exact ⟨JetRate.of_jets hh,hr,by rw [zero_add]; exact JetGap.compared hh⟩

theorem power {f g : V → ℝ} (hu : Tendsto U l atTop) (hh : PairRate l U x y k a b f g) (n : ℕ) :
    PairRate l U x y k (↑n*a) b (f^n) (g^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero,Nat.cast_zero,zero_mul]; exact of_jets (Jets.const hu 1)
  | succ n ih =>
    rw [pow_succ,pow_succ,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact ih.bilin hu hh (ContinuousLinearMap.mul ℝ ℝ)

end PairRate

end Hilbert16.Insertion

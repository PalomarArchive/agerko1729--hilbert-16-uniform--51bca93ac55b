module

public import Hilbert16.Insertion.InverseRates

@[expose] public section

/-! Relative comparison of jets at two different sequences of points.
Both the weight and its reciprocal can have nonzero growth rates. -/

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

def JetGap (l : Filter ι) (U : ι → ℝ) (x y : ι → V) (k : ℕ) (b : ℝ)
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] (f g : V → H) : Prop :=
  match k with
  | 0 => Rate l U b (fun i => f (x i) - g (y i))
  | k+1 => Rate l U b (fun i => f (x i) - g (y i)) ∧ JetGap l U x y k b (fderiv ℝ f) (fderiv ℝ g)

structure PairRate (l : Filter ι) (U : ι → ℝ) (x y : ι → V) (k : ℕ) (a b : ℝ) (f g : V → E) : Prop where
  left : JetRate l U x 0 k a f
  right : JetRate l U y 0 k a g
  gap : JetGap l U x y k (a+b) f g

variable {f g p q : V → E}
namespace JetGap
theorem value (h : JetGap l U x y k b f g) : Rate l U b (fun i => f (x i)-g (y i)) := by
  cases k with
  | zero => exact h
  | succ k => exact h.1

theorem lower (h : JetGap l U x y (k+1) b f g) : JetGap l U x y k b f g := by
  induction k generalizing E with
  | zero => exact h.1
  | succ k ih => exact ⟨h.1,ih h.2⟩

theorem weaken (h : JetGap l U x y k b f g) (he : a ≤ b) : JetGap l U x y k a f g := by
  induction k generalizing E with
  | zero => exact h.value.weaken he
  | succ k ih => exact ⟨h.1.weaken he,ih h.2⟩

theorem congr (h : JetGap l U x y k b f g) (hf : NearEq l x f p) (hg : NearEq l y g q) :
    JetGap l U x y k b p q := by
  induction k generalizing E with
  | zero => exact h.value.congr ((hf.and hg).mono fun _ h => congrArg₂ (· - ·) h.1.eq_of_nhds h.2.eq_of_nhds)
  | succ k ih => exact ⟨(ih h.lower hf hg).value,ih h.2 hf.deriv hg.deriv⟩

theorem compared (h : Jets l U b x y k f g) : JetGap l U x y k b f g := by
  induction k generalizing E with
  | zero => exact h.diff
  | succ k ih => exact ⟨h.1.diff,ih h.2.2.2⟩

theorem equal (f : V → E) : JetGap l U x x k b f f := by
  induction k generalizing E with
  | zero => exact Rate.zero (Eventually.of_forall fun _ => sub_self _)
  | succ k ih => exact ⟨Rate.zero (Eventually.of_forall fun _ => sub_self _),ih _⟩

end JetGap

namespace PairRate
theorem diff (h : PairRate l U x y (k+1) a b f g) :
    PairRate l U x y k a b (fderiv ℝ f) (fderiv ℝ g) :=
  ⟨by simpa only [sub_zero] using h.left.2.2,by simpa only [sub_zero] using h.right.2.2,h.gap.2⟩

theorem lower (h : PairRate l U x y (k+1) a b f g) : PairRate l U x y k a b f g :=
  ⟨h.left.lower,h.right.lower,h.gap.lower⟩

theorem weaken (h : PairRate l U x y k a b f g) (hc : c ≤ a) (hd : c+d ≤ a+b) : PairRate l U x y k c d f g :=
  ⟨h.left.weaken hc,h.right.weaken hc,h.gap.weaken hd⟩

theorem jets (h : PairRate l U x y k 0 b f g) : Jets l U b x y k f g := by
  induction k generalizing E with
  | zero => exact ⟨h.left.value,h.right.value,by simpa only [zero_add,comp_apply] using h.gap.value⟩
  | succ k ih => exact ⟨(ih h.lower).value,h.left.2.1,h.right.2.1,ih h.diff⟩

end PairRate

end Hilbert16.Insertion

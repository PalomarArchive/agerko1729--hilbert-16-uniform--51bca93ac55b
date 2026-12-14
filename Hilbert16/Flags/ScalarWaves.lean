module

public import Hilbert16.Flags.ComposeValue

@[expose] public section

/-! Scalar transition data. The equations are divided by the
next Jacobian before forming the frozen surrogate, so the coefficient
algebra needs only a representative of its reciprocal. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Spectrum
open Exponent TrialSegment
variable {R T : Type*} [CommRing R] [CommRing T] (S : Spectrum 1)

abbrev ScalarArray (R : Type*) := Exponent 1 → ℕ → R

variable (C : ScalarArray R) (H : R)

def packet (w : List Unit) : Series 1 R := by
  classical
  refine Series.ofCoeff (fun p => if p ∈ S.M then C p w.length else 0) (S.tree.mono ?_)
  intro p hp
  by_contra! hn
  exact hp (ite_eq_right hn)

theorem packet_on (w) : S.On (S.packet C w) := by
  classical
  intro p hp
  by_contra! hn
  exact hp (ite_eq_right hn)

theorem packet_coeff (w) {p} (hp : p ∈ S.M) : (S.packet C w).coeff p = C p w.length := by
  classical exact ite_eq_left hp

def restArray (C : ScalarArray R) (H : R) : ScalarArray R :=
  fun p k => if p = 0 ∧ k < 2 then 0 else H * C p k

def scalarTerms (_ : Unit) := S.packet (restArray C H)

theorem terms_regular : S.Regular (S.scalarTerms C H) :=
  ⟨fun _ w => S.packet_on _ w,fun _ => by simp [scalarTerms,packet_coeff _ _ _ S.M.zero_mem,restArray],
    fun _ _ => by simp [scalarTerms,packet_coeff _ _ _ S.M.zero_mem,restArray]⟩

def jump := S.implicitRoot (1 : Matrix Unit Unit R) (S.scalarTerms C H)
def output (E : ScalarArray R) := S.evaluate (S.packet E) (S.jump C H)

theorem jump_pos (i) : S.Increment (S.jump C H i) := S.implicitRoot_increment _ _ _
theorem output_on (E) : S.On (S.output C H E) := S.evaluate_on _ _
theorem output_zero (E) : (S.output C H E).coeff 0 = E 0 0 := by
  rw [output,S.coeff_evaluate_zero (S.packet_on _) (S.jump_pos _ _),S.packet_coeff _ _ S.M.zero_mem]
  rfl

theorem sum_short_scalar (C : ℕ → T) (N : ℕ) (d : T) :
    (∑ w ∈ short Unit N, C w.length * (w.map (fun _ => d)).prod) = ∑ k ∈ Finset.range N, C k * d^k := by
  have he (w : List Unit) : w = List.replicate w.length () := by
    induction w with
    | nil => rfl
    | cons a w ih => simpa [List.replicate_succ] using congrArg (List.cons ()) ih
  refine Finset.sum_bij (fun w _ => w.length) (fun _ h => Finset.mem_range.mpr (mem_short.mp h)) ?_ ?_ ?_
  · intro u _ v _ h; rw [he u,he v,h]
  · intro k hk; exact ⟨List.replicate k (),by simpa using hk,List.length_replicate ..⟩
  intro u _; rw [he u]; simp

end Hilbert16.Flags.Spectrum

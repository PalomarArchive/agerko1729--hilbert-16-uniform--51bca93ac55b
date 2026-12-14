module

public import Hilbert16.Insertion.ClearedInverse

@[expose] public section

/-! Keep the formulas for later solves. Only reciprocals of
visible divisors may occur, including those of regular Jacobians. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Flags

inductive Calculated (D : Chart) (L : HitFloor) (S : Set D.Scalar) : D.Scalar → Prop
  | input {f} (h : f ∈ S) : Calculated D L S f
  | constant (r : ℝ) : Calculated D L S (fun _ => r)
  | ordinary (u : D.box.Y →L[ℝ] ℝ) : Calculated D L S (u ∘ Prod.snd)
  | weight (a : Exponent D.n) (ha : 0 ≤ a) : Calculated D L S (D.W.monomial a)
  | add {f g} (h : Calculated D L S f) (k : Calculated D L S g) : Calculated D L S (f+g)
  | neg {f} (h : Calculated D L S f) : Calculated D L S (-f)
  | mul {f g} (h : Calculated D L S f) (k : Calculated D L S g) : Calculated D L S (f*g)
  | inv {f} (h : Calculated D L S f) (k : Divisor D L f) : Calculated D L S f⁻¹
  | diff {f} (h : Calculated D L S f) (v : D.box.X × D.box.Y) : Calculated D L S (Scales.diff f v)
  | germ {f g} (h : Calculated D L S f) (he : f =ᶠ[D.box.nearby] g) : Calculated D L S g

namespace Calculated
variable {D : Chart} {L : HitFloor} {S : Set D.Scalar} {f : D.Scalar} (h : Calculated D L S f)

def ring (D : Chart) (L : HitFloor) (S : Set D.Scalar) : D.box.GermRing where
  ring := { carrier := {f | Calculated D L S f}, zero_mem' := constant 0, one_mem' := constant 1,
            add_mem' := add, neg_mem' := neg, mul_mem' := mul }
  germ := germ
  constants := constant

include h

theorem cleared {X : Type} {R : Subring (X → ℝ)} {p : D.box.X × D.box.Y → X}
    (H : Cleared.Model R D L p) (hi : ∀ u ∈ S, Cleared R L p u)
    (ho : ∀ u : D.box.Y →L[ℝ] ℝ, Cleared R L p (u ∘ Prod.snd))
    (hw : ∀ a, 0 ≤ a → Cleared R L p (D.W.monomial a)) :
    Cleared R L p f := by
  induction h with
  | input hu => exact hi _ hu
  | constant r => exact Cleared.from_base (p := p) (H.constants r)
  | ordinary u => exact ho u
  | weight a ha => exact hw a ha
  | add _ _ ih ik => exact ih.add ik
  | neg _ ih => exact ih.neg
  | mul _ _ ih ik => exact ih.mul ik
  | inv _ k ih => exact ih.inv k
  | diff _ v ih => exact H.diff ih v
  | germ _ he ih => exact ih.congr he

theorem signed {K : GraphRules} (T : K.Differential) (W : K.WidthRules)
    {g} (hg : K.Signed D g) (hi : ∀ u ∈ S, K.Signed D u) : K.Signed D f := by
  induction h with
  | input hu => exact hi _ hu
  | constant r => exact hg.from_mem (hg.constant r)
  | ordinary u =>
    cases hg with
    | intro G hh _ => exact .intro G hh (K.ordinary G hh (u.analyticAt _))
  | weight a _ => exact hg.weight a
  | add _ _ ih ik => exact hg.from_mem ((K.algebra _).add_mem ih.mem ik.mem)
  | neg _ ih => exact hg.from_mem ((K.algebra _).neg_mem ih.mem)
  | mul _ _ ih ik => exact hg.from_mem ((K.algebra _).mul_mem ih.mem ik.mem)
  | inv _ k ih => exact T.inverse ih k.monomial
  | diff _ v ih => exact T.partials ih v
  | germ _ he ih => exact GraphRules.Signed.germ W ih he

end Calculated
end Hilbert16.Insertion

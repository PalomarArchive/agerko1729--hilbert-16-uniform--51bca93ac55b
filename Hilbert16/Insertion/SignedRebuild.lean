module

public import Hilbert16.Insertion.AlgebraCore
public import Hilbert16.Insertion.RebuildError

@[expose] public section

/-! Re-expanding a core uses the original signed algebra at every
finite depth. The only reciprocal needed by the pivot operator is
that of a regular Jacobian. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.GraphRules
open Elimination Box Flags
variable {B : Chart} {K : GraphRules} {F : B.Scalar} {A : B.box.Axis} {m : ℕ} (C : A.Contacts F m)
  (h : K.Signed B F)

include h

theorem Signed.from_mem {f : B.Scalar} (hf : f ∈ K.algebra B) : K.Signed B f := by
  cases h with
  | intro G hg _ => exact .intro G hg hf

theorem Signed.pivot : K.Signed B (Insertion.pivot C) := by
  cases h with
  | intro G hg hF => exact .intro G hg (K.jet G hg hF (m-1) _)

theorem Signed.jacobian : B.box.Stable (Insertion.jacobian C) := by
  have ht := (A.root_contact C).derivative_limit (Signed.pivot C h).differentiated.analytic
  obtain ⟨c,hc,ht⟩ := ht
  exact stable_of_limit (ht.mono_left B.box.ranges_le_nearby) hc

theorem Signed.constant (v : ℝ) : (fun _ => v) ∈ K.algebra B := by
  cases h with
  | intro G hg _ => exact K.ordinary G hg (g := fun _ => v) analyticAt_const

variable (D : K.Differential) {f : B.Scalar} (hf : K.Signed B f)
include D hf

theorem Differential.iterate (j : ℕ) : K.Signed B (Insertion.iterate C f j) := by
  induction j with
  | zero => exact hf
  | succ j ih =>
    have ht := D.inv (D.partials (Signed.pivot C h) (0,A.dir)) (Signed.jacobian C h)
    refine h.from_mem ?_
    rw [Insertion.iterate,div_eq_mul_inv]
    exact (K.algebra _).mul_mem (D.partials ih _).mem ht.mem

theorem Differential.rebuild (n : ℕ) : K.Signed B (Insertion.rebuild C f n) := by
  have he : Insertion.rebuild C f n =
      ∑ j ∈ Finset.range n, (-pivot C)^j * (fun _ => (j.factorial:ℝ)⁻¹) * Insertion.iterate C f j := by
    funext z; simp only [Insertion.rebuild,Finset.sum_apply,Pi.mul_apply,Pi.pow_apply,Pi.neg_apply,div_eq_mul_inv]
  rw [he]
  let R := K.algebra B
  exact h.from_mem (R.sum_mem fun j _ => R.mul_mem (R.mul_mem
    (R.pow_mem (R.neg_mem (Signed.pivot C h).mem) j) (h.constant _)) (Differential.iterate C h D hf j).mem)

variable (W : K.WidthRules) (hb : B.box.BoundedValues f)
include W hb

theorem Differential.rebuild_jets {ι : Type*} {l : Filter ι} (L : Floor l) {x : ℕ → ι → B.box.X × B.box.Y}
    (hx : ∀ᶠ n in atTop, Tendsto (x n) l B.box.ranges)
    (hw : ∀ᶠ n in atTop, ∃ M : ℝ, ∀ᶠ i in l, |pivot C (x n i)| ≤ M * L.r i) (k : ℕ) :
    Reexpansion.Jets (Reexpansion.lifts L) (Reexpansion.points x) (Reexpansion.points x) k
      (fun _ => f ∘ freeze C) (Reexpansion.family (Insertion.rebuild C f)) :=
  Insertion.rebuild_jets C L
    (D.core W (Signed.pivot C h) (bounded_of_limit (A.root_contact C).base)) (D.core W hf hb) hx hw k

end Hilbert16.Insertion.GraphRules

module

public import Hilbert16.Insertion.RebuildDepth

@[expose] public section

/-! Inverse powers of the rebuilt divisor are available in the
calling algebra. The proof only inverts a monomial and a unit. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.GraphRules
open Elimination Box Flags
variable {K : GraphRules} {B D : Chart} {A : B.box.Axis} {F : B.Scalar} {m : ℕ} (C : A.Contacts F m)
  (h : K.Signed B F) (T : K.Differential) (W : K.WidthRules)
include h

theorem Signed.inverse_weight (a : Exponent B.n) : K.Signed B (B.W.monomial a)⁻¹ := by
  have he := (h.from_mem (K.algebra B).one_mem).normalize a
  rwa [Scales.normalize,one_div] at he

include T W in
set_option maxHeartbeats 600000 in
theorem Differential.rebuilt_inverse {a : Exponent B.n} (ha : 0 < a) {p : D.box.X × D.box.Y → B.box.X × B.box.Y}
    (pull : ∀ {f}, K.Signed B f → K.Signed D (f ∘ p))
    (ht : Tendsto (p ∘ D.box.slice) D.box.slices B.box.ranges)
    (L : Floor D.box.slices) {M : ℝ} (hw : ∀ᶠ i in D.box.slices, |pivot C (p (D.box.slice i))| ≤ M * L.r i)
    {q n : ℕ} (hn : q+1 < n) {c : ℝ} (hc : 0 < c)
    (hd : ∀ᶠ i in D.box.slices, c * L.r i^q ≤ B.W.monomial a (p (D.box.slice i))) :
    K.Signed D ((Insertion.rebuild C (B.W.monomial a) n ∘ p)⁻¹) := by
  let f := B.W.monomial a
  let g := Insertion.rebuild C f n
  have hf := h.weight a
  have hz := T.core W (Signed.pivot C h) (bounded_of_limit (A.root_contact C).base)
  have hg := T.core W hf (bounded_of_limit (B.W.small ha B.box.b))
  have hs : D.box.Stable (B.W.normalize a g ∘ p) := by
    refine ⟨1,one_ne_zero,?_⟩
    cases h with
    | intro G hG _ => exact rebuild_monomial C L ht hw hz (W.tame G hG) ha hg hn hc hd
  have hr := T.inv (pull ((Differential.rebuild C h T hf n).normalize a)) hs
  have he := pull (h.inverse_weight a)
  have hh := he.from_mem ((K.algebra D).mul_mem he.mem hr.mem)
  convert! hh using 1
  symm
  funext z
  change (f (p z))⁻¹ * (g (p z) / f (p z))⁻¹ = (g (p z))⁻¹
  rw [inv_div,div_eq_mul_inv,← mul_assoc,inv_mul_cancel₀ (B.W.pos _ _).ne',one_mul]

end Hilbert16.Insertion.GraphRules

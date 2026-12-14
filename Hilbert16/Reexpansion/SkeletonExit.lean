module

public import Hilbert16.Reexpansion.SmallFactors

@[expose] public section

/-!
# Realizing a negligible tree with an external width

This result concerns the real *reference* maps. When the
width is kept independent and fixed on each slice, one needs
a uniform estimate on the small-monomial exits of the tree.
An anchor estimate by itself need not be uniform in these
ordinary variables. The subsequent realization can instead
use a width that varies with the ordinary inputs.
-/

noncomputable section
open Filter Function Topology
namespace Hilbert16.Reexpansion.External
open Elimination Box

variable {B : Chart} {F : B.Scalar} {a : Flags.Exponent B.n} {L : HitFloor} {P : Language}

theorem small_charge (hm : L.Negligible (B.values (B.W.monomial a)))
    (hc : ∃ p : ℕ, 0 < p ∧ ∀ᶠ t in B.box.slices,
      B.W.charge a (B.box.atHit t.1) ≤ (p:ℝ)*B.W.charge a (B.box.slice t)) :
    (sliced B.box L).Negligible (B.W.monomial a ∘ B.box.slice) := by
  obtain ⟨p,hp,hc⟩ := hc
  intro k
  filter_upwards [hc,tendsto_fst.eventually (hm (k*p)),tendsto_fst.eventually L.pos] with t hc hm hr
  change |B.W.monomial a (B.box.slice t)| ≤ L.r t.1^k
  change |B.W.monomial a (B.box.atHit t.1)| ≤ L.r t.1^(k*p) at hm
  rw [abs_of_pos (B.W.pos _ _)]
  rw [abs_of_pos (B.W.pos _ _),pow_mul] at hm
  by_contra! h
  apply (pow_lt_pow_left₀ h (pow_nonneg hr.le _) hp.ne').not_ge
  refine le_trans ?_ hm
  unfold Scales.monomial
  rw [← Real.exp_nat_mul,Real.exp_le_exp,mul_neg]
  exact neg_le_neg hc

def SmallExit (P : Language) : Prop :=
  ∀ (B : Chart) (F : B.Scalar) (L : HitFloor) (H : B.W.First F),
    P.normal B (B.W.normalize H.order F) → L.Negligible (B.values (B.W.monomial H.order)) →
      (sliced B.box L).Negligible (B.W.monomial H.order ∘ B.box.slice)

theorem squeeze (hs : SmallExit P) (ht : P.Skeleton B F L) (ha : Spreads B.box F) : Squeeze B.box F L := by
  induction ht with
  | sub σ hs₁ _ ih => exact Squeeze.carry (Change.subseq _ σ hs₁) (ih (ha.sub hs₁))
  | identity he => exact Squeeze.identity he ha
  | small H hd hm => exact Squeeze.small H (hs _ _ _ H hd hm)
  | divide H ho _ _ ih => exact (ih (ha.normalize _ H.order)).divide ho
  | simple _ _ C hh => exact Squeeze.simple C hh
  | coarse S _ hw _ _ ih => exact Squeeze.coarse hw (ih (spreads (analytic_mass S.C)))
  | rescale S _ T _ _ ih => exact Squeeze.rescale T (ih (spreads T.expanded.analytic))

end Hilbert16.Reexpansion.External

module

public import Hilbert16.Interior.SceneSteep
public import Hilbert16.Interior.SceneCaseRoot

@[expose] public section

/-! # Only a nonzero rational limiting slope can require a further tilt -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Scene
open Dulac
variable {d : ℕ} {U : Generic (RegularField d)} (A : Sheet U)

theorem Sheet.or_rational : covered U ∨
    A.k = 0 ∧ ∃ q : ℚ, q ≠ 0 ∧ Tendsto A.ratio U.tested (𝓝 (q:ℝ)) := by
  rcases A.tracked.trichotomy A.price_pos with ht|ht|⟨s,hs,ht⟩
  · exact .inl (A.small ht)
  · exact .inl (A.steep ht)
  change Tendsto A.price U.tested (𝓝 s) at ht
  by_cases hk : A.k = 0
  swap
  · exact .inl (A.comparable hk hs ht)
  by_cases hl : A.l = 0
  swap
  · exact .inl (A.swap.comparable (neg_ne_zero.mpr hl) (inv_pos.mpr hs)
      ((ht.inv₀ hs.ne').congr' (.of_forall fun _ => (A.swap_price _).symm)))
  by_cases h : ∀ i, A.r i ≠ 0 → (A.r i:ℝ)+(A.β i:ℝ)*(A.f (A.point,0)*s) ≠ 0
  · exact .inl (A.flat hl hk ht h)
  push Not at h
  obtain ⟨i,hr,h⟩ := h
  have hb : A.β i ≠ 0 := by
    intro he
    simp [he,hr] at h
  let q := -A.r i / A.β i
  have he : (q:ℝ) = s*A.f (A.point,0) := by
    rw [show (q:ℝ) = -(A.r i:ℝ)/(A.β i:ℝ) by simp [q],div_eq_iff (show (A.β i:ℝ) ≠ 0 by exact_mod_cast hb)]
    linear_combination -h
  exact .inr ⟨hk,q,div_ne_zero (neg_ne_zero.mpr hr) hb,he.symm ▸ ht.mul A.unit_limit⟩

theorem Annular.covered (H : Annular U RegularField.V) : covered U := by
  obtain ⟨B⟩ := H.monomial.label
  rcases (Monomial.Label.sheet B).or_rational with h|⟨h,_⟩
  · exact h
  change ((H.monomial.power:ℤ):ℚ) = 0 at h
  have he : H.monomial.power = 0 := by exact_mod_cast h
  change (((H.j.val+1:ℕ):ℤ)-0)-1 = 0 at he
  have := H.positive
  omega

theorem ready.covered (h : ready U RegularField.V) : covered U := by
  rcases h with h|h|h
  · exact h.elim Stationary.covered
  · exact h.elim Regular.covered
  exact h.elim Annular.covered

end Hilbert16.Interior.Scene

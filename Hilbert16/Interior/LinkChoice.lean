module

public import Hilbert16.Interior.LinkArg

@[expose] public section

/-! # Alternative for a nonnegative linear argument -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Links
open Elimination
variable {n : ℕ} {z : ℕ → Fin n → ℝ} (C : Flagged z)
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (q : (Fin n → ℝ) →L[ℝ] X) (v : X →L[ℝ] ℝ)

def low := ∃ M : ℝ, ∀ᶠ i in atTop, v (hits C q i) ≤ M

theorem growth (h : ∀ᶠ i in atTop, 0 ≤ v (hits C q i)) :
    low C q v ∨ Nonempty (Bridge.Clock C (v ∘ q ∘ C.back)) := by
  rcases Bridge.linear_clock C (v.comp q) h with ⟨A,c,he⟩|hh
  · left
    have ht := (((A.continuous.tendsto _).comp C.box.hy).add_const c).eventually_lt_const
      (lt_add_one (A C.box.b + c))
    refine ⟨A C.box.b+c+1,?_⟩
    filter_upwards [C.domain,ht] with i hi ht
    have hv := he (C.box.atHit i)
    rw [C.hit,C.back_coords hi] at hv
    exact hv.le.trans ht.le
  exact .inr hh

theorem growth_mul {s : ℝ} (hs : 0 < s) (h : ∀ᶠ i in atTop, 0 ≤ v (hits C q i)) :
    low C q v ∨ Nonempty (Bridge.Clock C (⇑(s • v) ∘ q ∘ C.back)) := by
  rcases growth C q (s • v) (h.mono fun _ hi => mul_nonneg hs.le hi) with ⟨M,hm⟩|hh
  · exact .inl ⟨M/s,hm.mono fun _ hi => (le_div_iff₀ hs).mpr (by rw [mul_comm]; exact hi)⟩
  exact .inr hh

end Hilbert16.Interior.Links


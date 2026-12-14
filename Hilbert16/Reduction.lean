module

public import Hilbert16.Statement
public import Hilbert16.Affine
public import Hilbert16.Rotation
public import Hilbert16.Rescale

@[expose] public section

/-!
# From the square to the whole plane (Theorem 3.16, Step 2)

We apply rescaling and one signed rotation to a *finite selection*
of arbitrary size. No fixed-field finiteness assumption is needed.
-/

namespace Hilbert16
open Dulac Set

theorem H_one : H 1 = 0 := by
  apply le_antisymm _ zero_le
  apply (H_le_iff 1 0).mpr
  intro P Q hp hq
  simp [affine_no_cycles hp hq]

def inSquare (P Q : Poly) : Set (Set Plane) :=
  {C | IsHyperbolicOrbit (field P Q) C ∧ C ⊆ Metric.ball 0 1}

theorem encard_bound_of_finsets {α : Type*} {S : Set α} {B : ℕ}
    (h : ∀ s : Finset α, (↑s : Set α) ⊆ S → s.card ≤ B) : S.encard ≤ B := by
  classical
  by_contra! hn
  have he : (↑(B+1) : ℕ∞) ≤ S.encard := by
    simpa using (ENat.add_one_le_iff (ENat.natCast_ne_top B)).mpr hn
  obtain ⟨T, hT, ht⟩ := exists_subset_encard_eq he
  have hf := finite_of_encard_eq_coe ht
  have hb := h hf.toFinset (by simpa using hT)
  rw [← hf.coe_toFinset, encard_coe_eq_coe_finsetCard] at ht
  have : hf.toFinset.card = B+1 := by exact_mod_cast ht
  omega

theorem degreeBound_of_square {d B : ℕ}
    (h : ∀ P Q : Poly, P.totalDegree ≤ d → Q.totalDegree ≤ d →
      (inSquare P Q).encard ≤ B) : DegreeBound d B := by
  intro P Q hp hq
  apply encard_bound_of_finsets
  intro s hs
  obtain ⟨P', Q', hp', hq', t, ht, hts⟩ := rescale hp hq s hs
  obtain ⟨P'', Q'', hp'', hq'', u, hu, hus⟩ := realize_hyperbolic hp' hq' Metric.isOpen_ball t hts
  have hsub : (↑u : Set (Set Plane)) ⊆ inSquare P'' Q'' := hus
  have hb := (encard_mono hsub).trans (h P'' Q'' hp'' hq'')
  rw [encard_coe_eq_coe_finsetCard] at hb
  have hb' : u.card ≤ B := by exact_mod_cast hb
  exact ht.le.trans (hu.trans hb')

end Hilbert16

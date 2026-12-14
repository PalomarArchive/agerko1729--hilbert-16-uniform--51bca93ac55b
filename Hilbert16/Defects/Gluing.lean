module

public import Hilbert16.Defects.FixedPath
public import Hilbert16.Gluing.Costs

@[expose] public section

/-! Exponential coercivity and subexponential factors for finite defect lists. -/

noncomputable section

namespace Hilbert16.Flags.Layout

open Filter Set Topology Gluing

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) (a : α) (b : Fin (n+1) → ℂ → ℂ) {i : Fin (n+1)}
  {M K A B C U ε J T X W c ρ R q Y : ℝ} {N : ℕ} {O Ω : Set ℂ} {S : Terms ℂ} {G : ℂ → ℂ}

/-- On its support each cost is the cutoff or junction weight itself.
An eventual condition suffices. -/
def DefectList (A B C U ε J : ℝ) (i : Fin (n+1)) (O : Set ℂ) (S : Terms ℂ) :=
  ∀ t ∈ S, ∀ᶠ z in far O ⊓ 𝓟 t.support, ∃ j X, prev i ≤ j ∧
    L.FirstSector a b B C j z ∧ L.DefectForm a b A U ε J i j z X (t.cost z)

variable {L a b}

namespace DefectList

variable (h : L.DefectList a b A B C U ε J i O S)
  (D : L.Along a b M A B C U ε N i T) (P : Request M C U ε J K N)
include h D P

theorem estimates (hc : 0 < c) (hρ : 0 < ρ) (hR : 0 ≤ R) (hq : 0 < q) (hY : 0 ≤ Y) :
    ∃ B' ≤ B, ∃ T', ε ≤ 2*c*T' ∧ L.Along a b M A B' C U ε N i T' ∧
      ∀ᶠ z in far O, ∀ t ∈ S, z ∈ t.support → L.FirstSector a b B' C (prev i) z ∧
        ∃ X, L.CostBounds a b M K B' c ρ R q Y i z X (t.cost z) := by
  obtain ⟨B',hB,T',hT,D',h'⟩ := D.fixed_comparisons P hc hρ hR hq hY
  refine ⟨B',hB,T',hT,D',(eventually_all_finset S).mpr fun t ht => ?_⟩
  have hu := eventually_far.mpr (show ∃ d, ∀ z ∈ O, d ≤ z.re → -B' ≤ z.re from ⟨-B',fun _ _ h => h⟩)
  filter_upwards [hu,eventually_inf_principal.mp (h t ht)] with z hz hh he
  obtain ⟨j,X,hj,hs,hf⟩ := hh he
  have h₁ : L.FirstSector a b B' C j z := ⟨hz,hs.2⟩
  exact ⟨D'.nest hj h₁,X,h' j hj z h₁ _ _ hf⟩

theorem exponential : Exponential O S (1/2) 1 := by
  obtain ⟨_,_,_,_,_,hE⟩ := h.estimates D P one_pos one_pos (le_refl 0) one_pos (le_refl 0)
  intro t ht
  refine eventually_inf_principal.mpr ?_
  filter_upwards [hE] with z hz hi
  obtain ⟨_,X,hX⟩ := hz t ht hi
  rw [one_mul,one_div_mul_eq_div]
  exact hX.exponential

lemma growth (hq : 0 < q) (hY : 0 ≤ Y) (t : Term ℂ) (ht : t ∈ S) :
    ∀ᶠ z in far O ⊓ 𝓟 t.support, L.FirstSector a b B C (prev i) z ∧
      Y * (1 + L.reScale a b (prev i) z + L.realPath a b (prev i) z.re) ≤ q * t.cost z := by
  obtain ⟨B',hB,_,_,_,hE⟩ := h.estimates D P one_pos one_pos (le_refl 0) hq hY
  refine eventually_inf_principal.mpr ?_
  filter_upwards [hE] with z hz hi
  obtain ⟨hs,X,hX⟩ := hz t ht hi
  exact ⟨⟨(neg_le_neg hB).trans hs.1,hs.2⟩,hX.growth⟩

/-- Whole-band growth factors (§5.19) are absorbable on the
individual supports, including the points on the old side. -/
theorem cofactor (hY : 0 ≤ Y) (hG : ∀ t ∈ S, ∀ᶠ z in far O ⊓ 𝓟 t.support,
    ‖G z‖ ≤ Real.exp (Y * (1 + L.reScale a b (prev i) z + L.realPath a b (prev i) z.re))) :
    Cofactor (far O) S G := by
  intro t ht c hc
  refine ⟨0,?_⟩
  filter_upwards [hG t ht,h.growth D P hc hY t ht] with z hg hz
  simpa using hg.trans (Real.exp_le_exp.mpr hz.2)

theorem dominates {p r : ℝ} (hp : p ∈ Icc 2 U) (hr : 0 < r)
    {E : CauchyGreen.Defects Ω G} (hE : Represents S r E) (ho : Ω ⊆ O) :
    E.Dominates (L.sideFn a b (prev i) A p) := by
  refine hE.dominates hr ho fun t ht H hH => ?_
  filter_upwards [h.growth D P one_pos hH.le t ht] with z hz _
  have hh := (D.strip _ z hz.1).upper p hp
  have hu := D.floor _ hz.1.1
  have hw : (L.sideFn a b (prev i) A p z).re ≤
      1 + L.reScale a b (prev i) z + L.realPath a b (prev i) z.re := by
    unfold reScale
    linarith [Real.exp_pos z.re]
  exact (mul_le_mul_of_nonneg_left hw hH.le).trans (by simpa only [one_mul] using hz.2)

/-- Formula-based cost criterion for the weighted maximum principle. -/
theorem defects (hG : Control (far O) S (CauchyGreen.dbar G)) :
    ∃ r > 0, ∃ d : ℝ, ∀ Ω ⊆ O, (∀ z ∈ Ω, d ≤ z.re) →
      ∃ E : CauchyGreen.Defects Ω G, Represents S r E ∧ E.c = 1/2 ∧ E.k = r ∧
        ∀ p ∈ Icc 2 U, E.Dominates (L.sideFn a b (prev i) A p) := by
  obtain ⟨r,hr,d,hd⟩ := hG.defects (h.exponential D P) (by norm_num) one_pos
  refine ⟨r,hr,d,fun Ω hΩ hh => ?_⟩
  obtain ⟨E,he,hc,hk⟩ := hd Ω hΩ hh
  rw [mul_one] at hk
  exact ⟨E,he,hc,hk,fun _ hp => h.dominates D P hp hr he hΩ⟩

end DefectList
end Hilbert16.Flags.Layout


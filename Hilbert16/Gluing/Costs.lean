module

public import Hilbert16.Gluing.Step
public import Hilbert16.CauchyGreen.Costs

@[expose] public section

/-!
# Passing defect lists to the weighted maximum theorem

All thresholds are fixed on the reference band before taking an
arbitrary subdomain. Each cost retains its own support.
-/

noncomputable section
open Set Filter Topology
namespace Hilbert16.Gluing
open CauchyGreen

def far (O : Set ℂ) : Filter ℂ := comap Complex.re atTop ⊓ 𝓟 O

theorem eventually_far {O : Set ℂ} {P : ℂ → Prop} :
    (∀ᶠ z in far O, P z) ↔ ∃ b : ℝ, ∀ z ∈ O, b ≤ z.re → P z := by
  rw [far,eventually_inf_principal,eventually_comap,eventually_atTop]
  constructor
  · rintro ⟨b,h⟩
    exact ⟨b,fun z hz hb => h z.re hb z rfl hz⟩
  · rintro ⟨b,h⟩
    exact ⟨b,fun u hu z he hz => h z hz (he.symm ▸ hu)⟩

def Exponential (O : Set ℂ) (D : Terms ℂ) (c k : ℝ) : Prop :=
  ∀ T ∈ D, ∀ᶠ z in far O ⊓ 𝓟 T.support, k * Real.exp (c * z.re) ≤ T.cost z

variable {O Ω : Set ℂ} {D : Terms ℂ} {G L : ℂ → ℂ} {c k : ℝ}

theorem Exponential.grows (h : Exponential O D c k) (hc : 0 < c) (hk : 0 < k) :
    Grows (far O) D := by
  intro T hT
  have hu : Tendsto Complex.re (far O ⊓ 𝓟 T.support) atTop :=
    tendsto_comap.mono_left (le_trans inf_le_left inf_le_left)
  exact tendsto_atTop_mono' _ (h T hT)
    ((Real.tendsto_exp_atTop.comp (hu.const_mul_atTop hc)).const_mul_atTop hk)

/-- Half the found exponential rate remains available for weighting
by a holomorphic factor. -/
structure Represents (D : Terms ℂ) (r : ℝ) (E : Defects Ω G) : Prop where
  count : E.q = D.card
  listed : ∀ i, ∃ T ∈ D, E.support i = T.support ∧ E.cost i = fun z => r*T.cost z

theorem Control.defects (h : Control (far O) D (dbar G))
    (hu : Exponential O D c k) (hc : 0 < c) (hk : 0 < k) :
    ∃ r > 0, ∃ b : ℝ, ∀ Ω ⊆ O, (∀ z ∈ Ω, b ≤ z.re) →
      ∃ E : Defects Ω G, Represents D r E ∧ E.c = c ∧ E.k = r*k := by
  classical
  obtain ⟨a,ha,h⟩ := h
  let r := a/2
  have hr := half_pos ha
  have hu' : ∀ᶠ z in far O, ∀ T ∈ D, z ∈ T.support → k * Real.exp (c * z.re) ≤ T.cost z :=
    (eventually_all_finset _).mpr fun T ht => eventually_inf_principal.mp (hu T ht)
  obtain ⟨b,hb⟩ := eventually_far.mp (h.and hu')
  refine ⟨r,hr,b,fun Ω hi hh => ?_⟩
  let e := D.equivFin.symm
  let T := fun i => (e i).val
  have he (z) : ∑ i, (T i).bound a z = envelope D a z :=
    (e.sum_comp (fun t => t.val.bound a z)).trans
      (Finset.sum_coe_sort D (fun t => t.bound a z))
  let E : Defects Ω G := {
    q := D.card
    support := fun i => (T i).support
    cost := fun i z => r * (T i).cost z
    c := c
    k := r*k
    hc := hc
    hk := mul_pos hr hk
    exponential := by
      intro i z hz ht
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((hb z (hi hz) (hh z hz)).2 (T i) (e i).property ht) hr.le
    defect := by
      intro z hz
      have hneg : -2*r = -a := by unfold r; ring
      simp only [← mul_assoc,hneg]
      exact ((hb z (hi hz) (hh z hz)).1).trans_eq (he z).symm }
  exact ⟨E,⟨rfl,fun i => ⟨T i,(e i).property,rfl,rfl⟩⟩,rfl,rfl⟩

theorem Represents.dominates {r : ℝ} (hr : 0 < r) {E : Defects Ω G}
    (he : Represents D r E) (hi : Ω ⊆ O)
    (hh : ∀ T ∈ D, ∀ H : ℝ, 0 < H →
      ∀ᶠ z in far O ⊓ 𝓟 T.support, 0 < (L z).re → H * (L z).re ≤ T.cost z) :
    E.Dominates L := by
  intro i H hH
  obtain ⟨T,ht,hs,hc⟩ := he.listed i
  obtain ⟨b,hb⟩ := eventually_far.mp (eventually_inf_principal.mp
    (hh T ht (H/r) (div_pos hH hr)))
  rw [hs,hc]
  refine ⟨b,fun z hz ht hu hx => ?_⟩
  have h := hb z (hi hz) hu ht hx
  rw [div_mul_eq_mul_div,div_le_iff₀ hr,mul_comm _ r] at h
  exact h

end Hilbert16.Gluing

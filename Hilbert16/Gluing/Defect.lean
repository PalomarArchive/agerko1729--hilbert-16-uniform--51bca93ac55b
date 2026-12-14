module

public import Mathlib.Algebra.Order.Group.Indicator
public import Hilbert16.Expansion.Decay

@[expose] public section

/-!
# Finite lists of defects with separate supports

A cofactor is estimated only where the defect it multiplies
is active. Rates can be weakened and lists combined even when
two of their supports coincide.
-/

noncomputable section
open Filter Set Topology
namespace Hilbert16.Gluing

variable {X : Type*}

/-- The unscaled cost U of a defect on its support. -/
structure Term (X : Type*) where
  support : Set X
  cost : X → ℝ

abbrev Terms (X : Type*) := Finset (Term X)

def Term.bound (T : Term X) (c : ℝ) : X → ℝ :=
  T.support.indicator (fun z => Real.exp (-c * T.cost z))

theorem Term.bound_nonneg (T : Term X) (c : ℝ) (x : X) : 0 ≤ T.bound c x :=
  indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _

def envelope (D : Terms X) (c : ℝ) (x : X) := ∑ T ∈ D, T.bound c x

theorem envelope_nonneg (D : Terms X) (c : ℝ) (x : X) : 0 ≤ envelope D c x :=
  Finset.sum_nonneg (fun _ _ => Term.bound_nonneg _ _ _)

def Grows (l : Filter X) (D : Terms X) : Prop :=
  ∀ T ∈ D, Tendsto T.cost (l ⊓ 𝓟 T.support) atTop

def Control (l : Filter X) (D : Terms X) (f : X → ℂ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in l, ‖f x‖ ≤ envelope D c x

def Cofactor (l : Filter X) (D : Terms X) (f : X → ℂ) : Prop :=
  ∀ T ∈ D, Expansion.Subexponential (l ⊓ 𝓟 T.support) T.cost f

variable {l : Filter X} {D E : Terms X} {f g : X → ℂ} {c d : ℝ}

theorem Control.congr (h : Control l D f) (he : f =ᶠ[l] g) : Control l D g := by
  obtain ⟨c,hc,h⟩ := h
  refine ⟨c,hc,?_⟩
  filter_upwards [h,he] with x hx he
  rwa [← he]

theorem Control.mono (h : Control l D f) (hi : D ⊆ E) : Control l E f := by
  obtain ⟨c,hc,h⟩ := h
  exact ⟨c,hc,h.mono fun x hx => hx.trans
    (Finset.sum_le_sum_of_subset_of_nonneg hi fun _ _ _ => Term.bound_nonneg _ _ _)⟩

theorem Grows.weaken (h : Grows l D) (hd : d < c) (B : ℝ) :
    ∀ᶠ x in l, B * envelope D c x ≤ envelope D d x := by
  have he : ∀ᶠ x in l, ∀ T ∈ D, B * T.bound c x ≤ T.bound d x := by
    refine (eventually_all_finset _).mpr fun T hT => ?_
    have ht := Real.tendsto_exp_atTop.comp ((h T hT).const_mul_atTop (sub_pos.mpr hd))
    have hu := eventually_inf_principal.mp (ht.eventually (eventually_ge_atTop B))
    filter_upwards [hu] with x hx
    unfold Term.bound
    by_cases hi : x ∈ T.support
    · rw [indicator_of_mem hi,indicator_of_mem hi]
      calc
        _ ≤ Real.exp ((c-d)*T.cost x) * Real.exp (-c*T.cost x) :=
          mul_le_mul_of_nonneg_right (hx hi) (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    · simp only [indicator_of_notMem hi,mul_zero,le_refl]
  filter_upwards [he] with x hx
  unfold envelope
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum hx

theorem Control.add (hf : Control l D f) (hg : Control l D g) (h : Grows l D) :
    Control l D (f+g) := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,hb,hg⟩ := hg
  let c := min a b / 2
  have hc := half_lt_self (lt_min ha hb)
  refine ⟨c,half_pos (lt_min ha hb),?_⟩
  filter_upwards [hf,hg,h.weaken (hc.trans_le (min_le_left a b)) 2,
    h.weaken (hc.trans_le (min_le_right a b)) 2] with x hx hy h₁ h₂
  change ‖f x + g x‖ ≤ envelope D (min a b / 2) x
  linarith [norm_add_le (f x) (g x)]

theorem Control.mul (hf : Control l D f) (hg : Cofactor l D g) (h : Grows l D) :
    Control l D (g*f) := by
  obtain ⟨a,ha,hf⟩ := hf
  refine ⟨a/2,half_pos ha,?_⟩
  have hh : ∀ᶠ x in l, ∀ T ∈ D, ‖g x‖ * T.bound a x ≤ T.bound (a/2) x := by
    refine (eventually_all_finset _).mpr fun T hT => ?_
    have he := (hg _ hT (a/4) (by linarith)).absorb (h _ hT) (d := -(a/2)) (by linarith)
    filter_upwards [eventually_inf_principal.mp he] with x hx
    unfold Term.bound
    by_cases hi : x ∈ T.support
    · rw [indicator_of_mem hi,indicator_of_mem hi]
      apply (mul_le_mul_of_nonneg_right (hx hi) (Real.exp_pos _).le).trans_eq
      rw [← Real.exp_add]
      congr 1
      ring
    · simp only [indicator_of_notMem hi,mul_zero,le_refl]
  filter_upwards [hf,hh] with x hx hh
  rw [Pi.mul_apply,norm_mul]
  apply (mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans
  unfold envelope
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum hh

theorem Control.single {T : Term X} (hg : Tendsto T.cost (l ⊓ 𝓟 T.support) atTop)
    (h : Expansion.Decays (l ⊓ 𝓟 T.support) T.cost f)
    (hz : ∀ᶠ x in l, x ∉ T.support → f x = 0) : Control l {T} f := by
  obtain ⟨c,hc,h⟩ := h
  refine ⟨c/2,half_pos hc,?_⟩
  filter_upwards [eventually_inf_principal.mp (h.absorb hg (half_lt_self hc)),hz] with x hx hz
  unfold envelope
  rw [Finset.sum_singleton,Term.bound]
  by_cases hi : x ∈ T.support
  · rw [indicator_of_mem hi]
    exact hx hi
  · rw [indicator_of_notMem hi,hz hi,norm_zero]

end Hilbert16.Gluing

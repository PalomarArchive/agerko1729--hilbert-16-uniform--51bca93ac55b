module

public import Hilbert16.Transfer.Gevrey.Order
public import Hilbert16.Transfer.Scale

@[expose] public section

/-! Realization of a Gevrey-1 series at a dependent scale.
The smoothed optimal order yields precisely the cutoff cost
allowed on the intermediate working bands. -/

noncomputable section

namespace Hilbert16.Flags.Layout.Moving

open Set Filter Topology Gluing

variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}

open Transfer Gevrey

variable {r : Fin (n+1)} {Y C K : ℝ} {g : ℕ → β × ℂ → ℂ}

def logScale (i : Fin (n+1)) (x : β × ℂ) := L.path (T.a x.1) (T.b x.1) i x.2
def modulus (i : Fin (n+1)) (x : β × ℂ) := Real.exp (T.logScale i x).re

lemma modulus_eq (i x) : T.modulus i x = ‖T.Z i x‖ := (Complex.norm_exp _).symm

def realize (r : Fin (n+1)) (δ : ℝ) (g : ℕ → β × ℂ → ℂ) (x : β × ℂ) :=
  truncate (δ*T.modulus r x) (fun j => g j x)

lemma dependent_log (T : L.Moving m A B U p) (hr : L.dep r) (hj : L.child r ≤ i) (hb : ∀ᶠ x in m, L.Holo B Y (T.b x)) :
    ∀ᶠ x in T.points k (T.zone i), AnalyticAt ℂ (sectionAt x.1 (T.logScale r)) x.2 ∧
      ‖deriv (sectionAt x.1 (T.logScale r)) x.2‖ ≤ Real.exp (2*T.val i x) := by
  let c := ((∑ j, |L.coeff r j|)+|Y|) * Real.exp 1 * 2
  have h := (T.val_large i k (T.zone i)).eventually (Defects.poly_exp c 2 one_pos)
  filter_upwards [T.here _ _,(T.anchor _ _).eventually hb,h] with x hx hb h
  let D := T.D x.1
  have hs := D.zone_sector i hx.1
  have hw := D.sector_window hs
  have ht := hb.analytic _ hw r hr
  refine ⟨D.dependent_hol hr hj hs ht,(D.dependent_rate hr hj hs ht (hb.rate _ hw r hr)).trans ?_⟩
  rw [one_mul] at h
  change _ * (Real.exp (T.val i x+1) * (2*T.val i x^2)) ≤ _
  rw [Real.exp_add,two_mul (T.val i x),Real.exp_add]
  unfold c at h
  linarith only [mul_le_mul_of_nonneg_left h (Real.exp_pos (T.val i x)).le]

def Coefficients (r : Fin (n+1)) (C K δ : ℝ) (k : ℕ) (O : β → Set ℂ) (g : ℕ → β × ℂ → ℂ) :=
  ∀ᶠ x in T.points k O, ∀ j < upper δ (T.modulus r x),
    AnalyticAt ℂ (sectionAt x.1 (g j)) x.2 ∧ ‖g j x‖ ≤ major C (K/T.modulus r x) j

variable [m.NeBot]

omit [m.NeBot] in
lemma modulus_cost (hr : L.dep r) (hj : L.child r ≤ i) (hi : i < r) (k : ℕ) :
    ∀ᶠ x in T.points k (T.zone i), (T.D x.1).Allowed i 1 x.2 (T.modulus r x) := by
  filter_upwards [T.here _ _] with x hx
  rw [T.modulus_eq]
  exact (T.D x.1).cutoff_allowed hr hj hi hx.1

lemma modulus_large (hr : L.dep r) (hj : L.child r ≤ i) (hi : i < r) (k : ℕ) :
    Tendsto (T.modulus r) (T.points k (T.zone i)) atTop := by
  refine tendsto_atTop_mono' _ ?_ (T.val_large i k _)
  filter_upwards [T.modulus_cost hr hj hi k,T.cost i k _ ⟨one_pos,le_rfl⟩ one_pos zero_le_one]
    with x he h
  obtain ⟨_,hh,_,h⟩ := h _ he
  linarith

theorem gevrey_regular_on (T : L.Moving m A B U p) (hr : L.dep r) (hj : L.child r ≤ i) (hi : i < r)
    (hb : ∀ᶠ x in m, L.Holo B Y (T.b x)) (hd : 0 < δ) (hC : 0 ≤ C) (hK : 0 ≤ K) (hs : K*δ ≤ 1/4)
    (ho : T.points k O ≤ T.points k (T.zone i)) (h : T.Coefficients r C K δ k O g) :
    T.Regular i k O (T.realize r δ g) := by
  let W := T.modulus r
  have hw := (T.modulus_large hr hj hi k).mono_left ho
  have ht : ∀ᶠ x in T.points k O, Order K δ (W x) :=
    ((hw.const_mul_atTop hd).eventually_ge_atTop 8).mono fun _ hx => ⟨hd,hK,hs,hx⟩
  have hl := (T.dependent_log (k := k) hr hj hb).filter_mono ho
  refine ⟨?_,⟨0,le_rfl,2*C,by positivity,?_⟩,?_⟩
  · filter_upwards [hl,h,ht] with x hh h ht
    exact Gevrey.smooth (radius_smooth hh.1 δ) ht.right
      (fun j hj => ((h j hj).1.restrictScalars (𝕜 := ℝ)).contDiffAt)
  · filter_upwards [h,ht] with x h ht
    have hh := ht.bounded hC (a := fun j => g j x) (fun j hj => (h j hj).2)
    rw [zero_mul,zero_add]
    exact hh.trans (by linarith [Real.add_one_le_exp (2*C)])
  obtain ⟨H,hH,h'⟩ := optimal_defect
  have hx : 0 < δ/32 := by positivity
  have hp := hw.eventually (Defects.poly_exp (H*C*δ) 1 hx)
  have hm := T.cost i k O ⟨one_pos,le_rfl⟩ hx (show (0:ℝ) ≤ 2 by norm_num)
  refine ⟨1,⟨one_pos,le_rfl⟩,δ/16,by positivity,?_⟩
  filter_upwards [hl,h,ht,hp,hm,(T.modulus_cost hr hj hi k).filter_mono ho] with x hl hg ht hp hm hW
  have ht' := h' (A := fun j => sectionAt x.1 (g j)) hl.1 ht hC hg
  obtain ⟨_,hZ,_,hm⟩ := hm _ hW
  refine .inr ⟨W x,hW,ht'.trans ?_⟩
  have hd' : ‖deriv (sectionAt x.1 (T.logScale r)) x.2‖ ≤ Real.exp (δ/32*W x) :=
    hl.2.trans (Real.exp_le_exp.mpr (by unfold W; linarith))
  rw [pow_one] at hp
  change H*C*(δ*W x)*_ * Real.exp (-(δ/8)*W x) ≤ _
  rw [← mul_assoc (H*C)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hp hd' (norm_nonneg _) (Real.exp_pos _).le)
    (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add,← Real.exp_add]
  congr 1
  unfold W
  ring

theorem gevrey_regular (T : L.Moving m A B U p) (hr : L.dep r) (hj : L.child r ≤ i) (hi : i < r)
    (hb : ∀ᶠ x in m, L.Holo B Y (T.b x)) (hd : 0 < δ) (hC : 0 ≤ C) (hK : 0 ≤ K) (hs : K*δ ≤ 1/4)
    (h : T.Coefficients r C K δ k (T.zone i) g) :
    T.Regular i k (T.zone i) (T.realize r δ g) := by
  exact T.gevrey_regular_on hr hj hi hb hd hC hK hs le_rfl h

end Hilbert16.Flags.Layout.Moving

module

public import Hilbert16.Transfer.One.Release
public import Hilbert16.Transfer.Generated.Stack

@[expose] public section

/-! Write the inverse action and all relative scales as
analytic ordinary factors times lex-positive monomials. -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Generated Filter Topology
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) {i j r : Fin (n+1)} {c : Fin (n+1) → ℝ}

def relative (r : Fin (n+1)) (c : Fin (n+1) → ℝ) (j : Fin (n+1)) :=
  if j < r ∧ c j ≠ 0 then L.coeff r - L.coeff j else L.coeff r

lemma relative_pos [l.NeBot] (hr : L.dep r) (hc : ∀ j < r, c j ≠ 0 → L.dep j) (j) :
    0 < exponent (L.child r) (L.relative r c j) := by
  unfold relative
  split
  next h =>
    obtain ⟨_,u,hu,ht⟩ := L.head_difference hr (hc _ h.1 h.2) h.1
    exact exponent_pos hu ht
  exact exponent_pos le_rfl (L.head_child hr)

def aux (r : Fin (n+1)) (c : Fin (n+1) → ℝ) (ρ : ℝ) (b : Fin (n+1) → ℂ) (a : ℂ)
    (ξ : Fin (n+1) → ℂ) : ℂ :=
  ρ + ((∑ j ∈ Finset.Iio r, (c j:ℂ)*Complex.exp (b j - b r)*ξ j) + Complex.exp (-b r)*a*ξ r)

@[simp] lemma aux_zero (r : Fin (n+1)) (c : Fin (n+1) → ℝ) (ρ b a) :
    aux r c ρ b a 0 = ρ := by simp [aux]

end Hilbert16.Flags.Layout

namespace Hilbert16.Flags.Layout.Moving

open Set Filter Topology Gluing

variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}


open Generated
open Transfer
variable {r : Fin (n+1)} {M C ρ γ : ℝ} {c : Fin (n+1) → ℝ}
  {g : One.Columns (β × ℂ)} {E : ℕ → One.Cutoff ρ} {v u : ℕ}

lemma layer_cut (hc : ∀ j, c j ≠ 0 → j ≤ i) (x) :
    T.layer c (Finset.Iic i) x = T.layer c Finset.univ x := by
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
  have hz : c j = 0 := by_contra fun h => hj (Finset.mem_Iic.mpr (hc j h))
  simp [hz]

lemma layer_mul (a : ℝ) (c : Fin (n+1) → ℝ) (S x) :
    T.layer (a • c) S x = (a:ℂ) * T.layer c S x := by
  simp [layer,Finset.mul_sum,mul_assoc]

lemma child_eq (hr : L.dep r) (hi : L.child r ≤ i) (x) :
    T.Z r x = Complex.exp (T.layer (L.coeff r) (Finset.Iic i) x + T.b x.1 r x.2) := by
  rw [T.layer_cut (fun _ h => (L.coeff_le_child h).trans hi)]
  exact congrArg Complex.exp (T.log_rewrite hr x)

def relativeInput (r : Fin (n+1)) (c : Fin (n+1) → ℝ) (x : β × ℂ) (j : Fin (n+1)) :=
  character (T.stack (L.child r).isLt) (.ofAdd (exponent (L.child r) (L.relative r c j))) x

lemma relativeInput_eq (x : β × ℂ) (j) :
    T.relativeInput r c x j = Complex.exp (-T.layer (L.relative r c j) (Finset.Iic (L.child r)) x) :=
  congrArg (fun a => Complex.exp (-a)) (T.charge_eq (L.relative r c j) (L.child r) x)

lemma relative_inv (hr : L.dep r) (x : β × ℂ) :
    T.Z r x * Complex.exp (-T.b x.1 r x.2) * T.relativeInput r c x r = 1 := by
  rw [T.relativeInput_eq,T.child_eq hr le_rfl,relative,ite_eq_right (by simp),
    ← Complex.exp_add,← Complex.exp_add]
  rw [add_neg_cancel_right,add_neg_cancel,Complex.exp_zero]

lemma relative_value [l.NeBot] (hr : L.dep r) (hj : L.dep j) (h : j < r) (hc : c j ≠ 0) (x : β × ℂ) :
    T.Z r x * Complex.exp (T.b x.1 j x.2 - T.b x.1 r x.2) * T.relativeInput r c x j = T.Z j x := by
  rw [T.relativeInput_eq,T.child_eq hr le_rfl,T.child_eq hj (L.head_difference hr hj h).1,
    relative,ite_eq_left ⟨h,hc⟩,T.layer_sub,← Complex.exp_add,← Complex.exp_add]
  congr 1
  ring

theorem action_aux [l.NeBot] (hr : L.dep r) (hc : ∀ j < r, c j ≠ 0 → L.dep j)
    (b : Fin (n+1) → ℂ) (x : β × ℂ) (he : ∀ j, L.dep j → b j = T.b x.1 j x.2) :
    T.action c r ρ G x = T.Z r x * aux r c ρ b (G x) (T.relativeInput r c x) := by
  have ht : T.Z r x * (∑ j ∈ Finset.Iio r, (c j:ℂ)*Complex.exp (b j-b r)*T.relativeInput r c x j) =
      T.layer c (Finset.Iio r) x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    by_cases hh : c j = 0
    · simp [hh]
    have hj := Finset.mem_Iio.mp hj
    have hp := hc _ hj hh
    rw [he _ hp,he _ hr,← T.relative_value hr hp hj hh x]
    ring
  have hs := T.relative_inv (c := c) hr x
  unfold action aux
  rw [mul_add,mul_add,ht,he _ hr]
  linear_combination -G x * hs

end Hilbert16.Flags.Layout.Moving

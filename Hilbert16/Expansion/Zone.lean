module

public import Hilbert16.Expansion.Isolation
public import Hilbert16.Expansion.Normalization

@[expose] public section

/-!
# The leading term in a transition zone (§6.25)

Earlier terms pay in the collar scale V. Later terms and the
remainder pay in the real part of the complex rate Z. The gap
between the cost and the loss only needs to be strictly positive
for each of the finitely many terms.
-/

noncomputable section
open Set Filter Topology
namespace Hilbert16.Expansion

variable {X : Type*} {l : Filter X} {Z A A' F C : X → ℂ} {V : X → ℝ}
  {a M : ℝ} {T : ℝ → X → ℂ} {I : Finset ℝ}

def normalize (Z A F : X → ℂ) (a : ℝ) : X → ℂ :=
  (fun x => Complex.exp (A x)) * weight Z a * F

theorem normalize_zero : normalize Z A F 0 = fun x => Complex.exp (A x) * F x := by
  ext x; simp [normalize,weight]

theorem normalize_small {c d : ℝ} (hV : Tendsto V l atTop) (hf : Estimate l V F c)
    (hl : ∀ᶠ x in l, (A x).re + a*(Z x).re ≤ d * V x) (hd : d < c) :
    Tendsto (normalize Z A F a) l (𝓝 0) := by
  have h : Estimate l V ((fun x => Complex.exp (A x)) * weight Z a) (-d) := by
    refine ⟨0,?_⟩
    filter_upwards [hl] with x hx
    rw [Pi.mul_apply,norm_mul,Complex.norm_exp,norm_weight,← Real.exp_add,Real.exp_le_exp]
    linarith
  exact Decays.tendsto ⟨_,by linarith,h.mul hf⟩ hV

/-- Quantitative gap inputs on a selected transition zone. The
last two lines of (6.7) give the inequalities for later terms
and for the remainder, respectively. -/
structure Zone (l : Filter X) (V : X → ℝ) (Z A F : X → ℂ) (T : ℝ → X → ℂ)
    (I : Finset ℝ) (a M : ℝ) : Prop where
  mem : a ∈ I
  collar : Tendsto V l atTop
  rate : Tendsto (fun x => (Z x).re) l atTop
  rest : Estimate l (fun x => (Z x).re) (F - ∑ b ∈ I, weight Z (-b) * T b) M
  residual : ∃ t : ℝ, t + a < M ∧ ∀ᶠ x in l, (A x).re ≤ t * (Z x).re
  earlier : ∀ b ∈ I, b < a → ∃ c d : ℝ, d < c ∧ Estimate l V (T b) c ∧
    ∀ᶠ x in l, (A x).re + (a-b)*(Z x).re ≤ d * V x
  later : ∀ b ∈ I, a < b → ∃ t D : ℝ, D+t < b-a ∧
    Estimate l (fun x => (Z x).re) (T b) (-D) ∧ ∀ᶠ x in l, (A x).re ≤ t*(Z x).re

namespace Zone
variable (h : Zone l V Z A F T I a M)

include h in
theorem others {b : ℝ} (hb : b ∈ I.erase a) :
    Tendsto (normalize Z A (T b) (a-b)) l (𝓝 0) := by
  obtain ⟨hne,hb⟩ := Finset.mem_erase.mp hb
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨c,d,hd,hc,hl⟩ := h.earlier b hb hlt
    exact normalize_small h.collar hc hl hd
  · obtain ⟨t,D,hd,hD,hl⟩ := h.later b hb hgt
    apply normalize_small (d := t+a-b) h.rate hD _ (by linarith)
    filter_upwards [hl] with x hx
    linarith

theorem decompose (ha : a ∈ I) :
    normalize Z A F a - normalize Z A (T a) 0 =
      normalize Z A (F - ∑ b ∈ I, weight Z (-b) * T b) a +
        ∑ b ∈ I.erase a, normalize Z A (T b) (a-b) := by
  have he (b : ℝ) : (fun x => Complex.exp (A x)) * weight Z a * (weight Z (-b) * T b) =
      normalize Z A (T b) (a-b) := by
    rw [← mul_assoc,mul_assoc _ (weight Z a),weight_mul,← sub_eq_add_neg]
    rfl
  have hr : normalize Z A (F - ∑ b ∈ I, weight Z (-b) * T b) a =
      normalize Z A F a - ∑ b ∈ I, normalize Z A (T b) (a-b) := by
    unfold normalize at he ⊢
    rw [mul_sub,Finset.mul_sum]
    simp_rw [he]
  rw [hr,← Finset.sum_erase_add _ _ ha,sub_self]
  abel

include h in
theorem isolate : Approaches l (normalize Z A F a) (normalize Z A (T a) 0) := by
  let G := F - ∑ b ∈ I, weight Z (-b) * T b
  obtain ⟨t,ht,hl⟩ := h.residual
  have hg : Tendsto (normalize Z A G a) l (𝓝 0) := by
    apply normalize_small h.rate h.rest _ ht
    filter_upwards [hl] with x hx
    linarith
  have hs : Tendsto (∑ b ∈ I.erase a, normalize Z A (T b) (a-b)) l (𝓝 0) := by
    have H := tendsto_finsetSum (I.erase a) (fun b hb => h.others hb)
    simp only [Finset.sum_const_zero,← Finset.sum_apply] at H
    exact H
  change Tendsto (normalize Z A F a - normalize Z A (T a) 0) l (𝓝 0)
  rw [decompose h.mem]
  have hh := hg.add hs
  rw [add_zero] at hh
  exact hh

include h in
/-- Induction step of Proposition 6.25. The tail exponent is evaluated
at two backgrounds whose *absolute* difference tends to zero. -/
theorem propagate (he : Approaches l A A') (hc : Bounded l C)
    (ht : Approaches l (normalize Z A' (T a) 0) C) :
    Approaches l (normalize Z A F a) C := by
  let u := fun x => Complex.exp (A x - A' x)
  have hu : Tendsto u l (𝓝 1) := by simpa only [Complex.exp_zero] using he.cexp
  refine h.isolate.trans ((perturb (E := fun _ => 0) ?_ hu tendsto_const_nhds (ht.bounded hc)).trans ht)
  rw [normalize_zero,normalize_zero]
  refine Eventually.of_forall fun x => ?_
  simp only [u,add_zero,← mul_assoc,← Complex.exp_add,sub_add_cancel]

end Zone
end Hilbert16.Expansion

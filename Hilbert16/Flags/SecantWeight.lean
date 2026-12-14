module

public import Hilbert16.Flags.SecantGrade
public import Hilbert16.Flags.PanelDeriv

@[expose] public section

/-! Variation of the exponential weight. No size hypothesis
on the imaginary part of the unperturbed phase is needed. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags
open Transfer Spectrum Expansion Implicit
variable {X : Type} {l : Filter X} {Z : X → ℂ}
    (hz : Tendsto (Complex.re ∘ Z) l atTop)
local notation "U" => Complex.re ∘ Z
local notation "G" => valueGrade hz

variable {a t : ℝ} {s h w v u : X → ℂ}

theorem secant_exp (hs : (G).holds a s) (ha : 0 < a) (hh : (G).Secant a 0 s 0 h w) :
    (G).Secant a 0 s 1 h (Complex.exp ∘ w) := by
  have ht : Rate l U a w := by
    have hv := hh.move ha.le hs
    rw [add_zero,sub_zero] at hv
    exact hv
  have hv := ((ht.decays ha).tendsto hz).norm.eventually_le_const (by simp : ‖(0:ℂ)‖ < 1)
  have he : (G).holds (2*a+0) (Complex.exp ∘ w - 1 - w) := by
    rw [add_zero,two_mul]
    exact ht.product ht (hv.mono fun i hi => (Complex.norm_exp_sub_one_sub_id_le hi).trans_eq (pow_two _))
  refine ⟨(G).one,hh.slope,?_⟩
  have hu := (G).add he hh.error
  rw [sub_zero,sub_add_sub_cancel] at hu
  exact hu

theorem secant_fixed {b : ℝ} (hu : (G).holds b u) : (G).Secant a b s u 0 u := by
  refine ⟨hu,(G).zero b,?_⟩
  simp only [sub_self,mul_zero];exact (G).zero _

theorem secant_weight (hs : (G).holds a s) (ha : 0 < a) (hh : (G).Secant a 0 s 0 h (v - Z)) (t : ℝ) :
    (G).Secant a t s (weight Z (-t)) (weight Z (-t) * ((fun _ => -(t:ℂ))*h)) (weight v (-t)) := by
  let k := fun _ : X => -(t:ℂ)
  have h₁ : (G).Secant a 0 s 0 (k*h) (k*(v-Z)) := by
    simpa only [mul_zero,zero_mul,add_zero] using (secant_fixed hz (Rate.const hz (-(t:ℂ)))).product hh ha.le hs
  have h₂ : (G).holds t (weight Z (-t)) :=
    Rate.of_estimate (weight_bound (.of_forall fun _ => le_rfl)) hz
  have h₃ := (secant_fixed hz h₂).product (secant_exp hz hs ha h₁) ha.le hs
  have he : weight Z (-t) * (Complex.exp ∘ (k*(v-Z))) = weight v (-t) := by
    ext i
    simp only [weight,k,Pi.mul_apply,Pi.sub_apply,comp_apply,Complex.ofReal_neg,← Complex.exp_add]
    ring_nf
  rwa [add_zero,mul_one,zero_mul,add_zero,he] at h₃

theorem secant_scale (hs : (G).holds a s) (ha : 0 < a) (hh : (G).Secant a 0 s 0 h (v-Z))
    (hv : Expansion.Estimate l (Complex.re ∘ v) u t) : (G).holds t u := by
  have ht : Rate l U a (v-Z) := by
    have he := hh.move ha.le hs
    rw [add_zero,sub_zero] at he
    exact he
  have he := ((ht.decays ha).tendsto hz).norm.eventually_le_const (by simp : ‖(0:ℂ)‖ < 1)
  obtain ⟨C,hC⟩ := hv
  apply Rate.of_estimate _ hz
  refine ⟨C+|t|,?_⟩
  filter_upwards [hC,he] with i hx hi
  apply hx.trans
  rw [Real.exp_le_exp]
  have h₁ : |(v i).re - (Z i).re| ≤ 1 := (Complex.abs_re_le_norm _).trans hi
  have h₂ := neg_le_of_abs_le (show |t*((v i).re-(Z i).re)| ≤ |t| from by
    rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) h₁)
  simp only [comp_apply]
  linarith


end Hilbert16.Flags

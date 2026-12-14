module

public import Hilbert16.Transfer.One.Rates
public import Hilbert16.Transfer.Gevrey.Compare

@[expose] public section

/-! The cutoff for a column is fixed independently of the
number of exponentials used in a later expansion. -/

noncomputable section

open Filter Topology
namespace Hilbert16.Transfer.One
open Expansion

variable {X : Type*} {l : Filter X} {V W : X → ℝ} {Q F : X → ℂ} {ρ c d B δ γ : ℝ}

variable {g : ℕ → X → ℂ} {a : ℝ}

structure Cutoff (ρ : ℝ) where
  C : ℝ
  K : ℝ
  δ : ℝ
  prefactor : 0 ≤ C
  base : 0 ≤ K
  pos : 0 < δ
  small : (K/(ρ/2))*δ ≤ 1/4

namespace Cutoff

def choose (hρ : 0 < ρ) (C K : ℝ) (hC : 0 ≤ C) (hK : 0 ≤ K) : Cutoff ρ where
  C := C
  K := K
  δ := (1/4)/(K/(ρ/2)+1)
  prefactor := hC
  base := hK
  pos := by positivity
  small := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith

variable (P : Cutoff ρ)

def Bounds (l : Filter X) (g : ℕ → X → ℂ) :=
  ∀ᶠ x in l, ∀ j, ‖g j x‖ ≤ Gevrey.major P.C P.K j

def term (Q : X → ℂ) (g : ℕ → X → ℂ) (j : ℕ) (x : X) : ℂ := g j x / Q x ^ j

def smooth (W : X → ℝ) (Q : X → ℂ) (g : ℕ → X → ℂ) (x : X) : ℂ :=
  Gevrey.truncate (P.δ*W x) (fun j => term Q g j x)

def frozen (a : ℝ) (Q : X → ℂ) (g : ℕ → X → ℂ) (x : X) : ℂ :=
  Gevrey.sum (fun j => term Q g j x) (⌊a*‖Q x‖⌋₊+1)

lemma order (hρ : 0 < ρ) (hw : Tendsto W l atTop) (ha : 0 < a) (hb : a ≤ P.δ) :
    ∀ᶠ x in l, Gevrey.Order (P.K/(ρ/2)) a (W x) := by
  have hK : 0 ≤ P.K/(ρ/2) := div_nonneg P.base (half_pos hρ).le
  filter_upwards [(hw.const_mul_atTop ha).eventually_ge_atTop 8] with x hx
  exact ⟨ha,hK,(mul_le_mul_of_nonneg_left hb hK).trans P.small,hx⟩

lemma terms (hρ : 0 < ρ) (hw : Tendsto W l atTop) (hq : ∀ᶠ x in l, ρ/2*W x ≤ ‖Q x‖)
    (hg : P.Bounds l g) : ∀ᶠ x in l, ∀ j, ‖term Q g j x‖ ≤ Gevrey.major P.C (P.K/(ρ/2)/W x) j := by
  filter_upwards [hw.eventually_gt_atTop 0,hq,hg] with x hw hq hg j
  exact Gevrey.major_div (half_pos hρ) hw (hg j) hq

lemma bounded (hρ : 0 < ρ) (hw : Tendsto W l atTop) (hq : ∀ᶠ x in l, ρ/2*W x ≤ ‖Q x‖)
    (hg : P.Bounds l g) : ∀ᶠ x in l, ‖P.smooth W Q g x‖ ≤ 2*P.C := by
  filter_upwards [P.terms hρ hw hq hg,P.order hρ hw P.pos le_rfl] with x ht hx
  exact hx.bounded P.prefactor (fun j _ => ht j)

lemma fixed (hρ : 0 < ρ) (hw : Tendsto W l atTop) (hq : ∀ᶠ x in l, ρ/2*W x ≤ ‖Q x‖)
    (hg : P.Bounds l g) (j : ℕ) : ∀ᶠ x in l,
      ‖P.smooth W Q g x - Gevrey.sum (fun i => term Q g i x) j‖ ≤
        2*Gevrey.major P.C (P.K/(ρ/2)) j / W x^j := by
  filter_upwards [P.terms hρ hw hq hg,P.order hρ hw P.pos le_rfl,
    (hw.const_mul_atTop P.pos).eventually_ge_atTop (j:ℝ)] with x ht hx hj
  exact hx.fixed P.prefactor hj (fun i _ => ht i)

lemma compare (R : Rates l V W Q ρ) (hg : P.Bounds l g)
    (ha : 0 < a) (hd : a*(2*ρ) ≤ P.δ) : Decays l W (P.smooth W Q g - frozen a Q g) := by
  let η := a*(ρ/2)
  have hp : 0 < η := mul_pos ha (half_pos R.pos)
  have hη : η ≤ P.δ := (mul_le_mul_of_nonneg_left (show ρ/2 ≤ 2*ρ by linarith [R.pos]) ha.le).trans hd
  refine ⟨η/8,by positivity,4*P.C,?_⟩
  filter_upwards [R.shape,P.terms R.pos R.width (R.shape.mono fun _ h => h.1) hg,
    P.order R.pos R.width P.pos le_rfl,P.order R.pos R.width hp hη] with x h ht hx hy
  have hl : η*W x ≤ a*‖Q x‖ := by unfold η; rw [mul_assoc]; gcongr; exact h.1
  have hu : a*‖Q x‖ ≤ P.δ*W x := by
    linarith only [mul_le_mul_of_nonneg_left h.2 ha.le,mul_le_mul_of_nonneg_right hd hx.size.le]
  refine (hx.compare (a := fun j => term Q g j x) hy P.prefactor hl hu (fun j _ => ht j)).trans ?_
  rw [sub_eq_add_neg,← neg_mul,Real.exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (4*P.C)]) (Real.exp_pos _).le

end Cutoff

end Hilbert16.Transfer.One


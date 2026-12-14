module

public import Hilbert16.Transfer.Residue.Summand

@[expose] public section

/-! An exponential reserve in the input Taylor series controls
all moments of the word loads. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type*}
open scoped Classical
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {L : Letters I} {J : Set Y}

namespace Letters
variable (L : Letters I) (g : I → ℂ) (e : ℝ)

def boost (i : I) := g i * (Real.exp (e*L.load i):ℂ)

lemma norm_boost (i : I) : ‖L.boost g e i‖ = ‖g i‖*Real.exp (e*L.load i) := by
  simp only [boost,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]

lemma coeff_boost (w : List I) : ‖L.coeff (L.boost g e) w‖ = ‖L.coeff g w‖*Real.exp (e*(w.map L.load).sum) := by
  induction w with
  | nil => simp [coeff]
  | cons i w ih =>
    simp only [coeff,norm_mul,norm_boost,ih,List.map_cons,List.sum_cons,mul_add,Real.exp_add]; ring

lemma prod_boost (w : List I) : ‖(w.map (L.boost g e)).prod‖ = ‖(w.map g).prod‖*Real.exp (e*(w.map L.load).sum) := by
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [List.map_cons,List.prod_cons,norm_mul,norm_boost,ih,List.sum_cons,mul_add,Real.exp_add]; ring

lemma lift_load {Q : Set I} (w : Active Q) : (L.lift Q).load w ≤ (w.val.map L.load).sum := by
  have ht (v : List I) :
      |(v.map L.left).sum.2| + |(v.map L.right).sum.2| + (v.map L.degree).sum * |L.damp.2| ≤ (v.map L.load).sum := by
    induction v with
    | nil => simp
    | cons i v ih =>
      simp only [List.map_cons,List.sum_cons,Nat.cast_add,Prod.snd_add,load]
      linarith [abs_add_le (L.left i).2 (v.map L.left).sum.2,abs_add_le (L.right i).2 (v.map L.right).sum.2]
  exact ht w.val
end Letters

namespace Family
variable (F : Family L J) {y : Y}

def restrict (V : Set Y) (h : IsOpen V) (hs : V ⊆ J) : Family L V :=
  ⟨F.A,F.M,F.B,F.g,F.u,h,fun i => (F.hg i).mono hs,F.hu.mono hs,fun y hy => F.fits y (hs hy),fun y hy => F.small y (hs hy)⟩

structure Reach (e : ℝ) : Prop where
  pos : 0 < e
  fits : ∀ y ∈ J, F.B.Fits (L.boost (F.g y) e)

variable {F} {e : ℝ}

lemma Reach.amp (h : F.Reach e) (hy : y ∈ J) (w : List I) :
    ‖F.amp w y‖ * (F.M^w.length/w.length.factorial) * Real.exp (e*L.mass w) ≤
      Real.exp (e*(1+|L.damp.2|)) * F.B.weightOf w := by
  have hp := F.B.mpos
  have hv := F.B.bound (h.fits y hy) w
  have hu : ‖F.amp w y‖ ≤ ‖L.coeff (F.g y) w‖ := by
    rw [Family.amp,norm_mul,norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (F.small _ hy))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu (by positivity)) (Real.exp_pos _).le).trans ?_
  rw [Letters.coeff_boost] at hv
  rw [Letters.mass,mul_add,Real.exp_add]
  convert mul_le_mul_of_nonneg_left hv (Real.exp_pos (e*(1+|L.damp.2|))).le using 1; ring

lemma Reach.moment (h : F.Reach e) (hy : y ∈ J) (w : List I) (d : ℕ) :
    ‖F.amp w y‖ * (F.M^w.length/w.length.factorial) * L.mass w^d ≤
      (Real.exp (e*(1+|L.damp.2|)) * (d.factorial/e^d)) * F.B.weightOf w := by
  have hp := F.B.mpos
  have he := h.pos
  have ht := Real.pow_div_factorial_le_exp (e*L.mass w) (mul_nonneg he.le (zero_le_one.trans (L.mass_ge w))) d
  have hv : L.mass w^d ≤ Real.exp (e*L.mass w) * (d.factorial/e^d) := by
    rw [← mul_div_assoc,le_div_iff₀ (pow_pos he _),mul_comm]
    rw [mul_pow,div_le_iff₀ (by positivity)] at ht
    exact ht
  calc
    _ ≤ ‖F.amp w y‖ * (F.M^w.length/w.length.factorial) * (Real.exp (e*L.mass w) * (d.factorial/e^d)) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    _ ≤ _ := by rw [← mul_assoc,mul_right_comm (Real.exp _)]; exact mul_le_mul_of_nonneg_right (h.amp hy _) (by positivity)

end Family
end Hilbert16.Transfer.Cluster


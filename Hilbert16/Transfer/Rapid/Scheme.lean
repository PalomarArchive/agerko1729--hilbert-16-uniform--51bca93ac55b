module

public import Hilbert16.Transfer.Rapid.Zone
public import Hilbert16.Transfer.Residue.Moment

@[expose] public section

/-! A weighted majorant with an exponential reserve in the
slow-layer degrees. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type*}
open scoped Classical
namespace Rapid
variable {L : Letters I} {ω : ℝ} {j i m n : ℕ}
open Residue
variable {δ B : ℝ} {N : ℕ} {u : Charge}
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {J : Set Y} {F : Family L J} {y : Y} {C d A T : ℝ} {w : List I}

def width (L : Letters I) (w : List I) := 1+(w.map fun i => (L.left i).1+(L.right i).1).sum
def boost (L : Letters I) (g : I → ℂ) (e : ℝ) (i : I) := g i * (Real.exp (e*((L.left i).1+(L.right i).1)):ℂ)

structure Scheme (F : Family L J) (ω : ℝ) extends Layers L ω where
  large : 4*F.A ≤ ω
  e : ℝ
  room : 0 < e
  fits : ∀ y ∈ J, F.B.Fits (boost L (F.g y) e)

lemma width_cons (i : I) (w : List I) : width L (i::w) = (L.left i).1+(L.right i).1+width L w := by
  unfold width; simp only [List.map_cons,List.sum_cons]; ring

lemma norm_boost (g : I → ℂ) (e : ℝ) (i : I) :
    ‖boost L g e i‖ = ‖g i‖*Real.exp (e*((L.left i).1+(L.right i).1)) := by
  rw [boost,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]

lemma coeff_boost (g : I → ℂ) (e : ℝ) (w : List I) :
    ‖L.coeff (boost L g e) w‖ * Real.exp e = ‖L.coeff g w‖ * Real.exp (e*width L w) := by
  induction w with
  | nil => simp [Letters.coeff,width]
  | cons i w ih =>
    rw [Letters.coeff,Letters.coeff,norm_mul,norm_mul,norm_mul,norm_mul,norm_boost,width_cons,mul_add e _ (width L w),
      Real.exp_add,mul_assoc,ih]
    ring

namespace Scheme
variable (P : Scheme F ω)
include P

lemma extent (w : List I) : 1 ≤ width L w ∧ ∀ a ∈ L.costs w, a.1 ≤ width L w := by
  induction w with
  | nil => simp [Letters.costs,Letters.rest,Letters.lead,Letters.order,Letters.charge,width,P.damp]
  | cons i w ih =>
    rw [width_cons]
    have hh : 0 ≤ (L.left i).1 := by rw [P.first]; exact mul_nonneg P.pos.le (Nat.cast_nonneg _)
    have hv : 0 ≤ (L.right i).1 := by rw [P.second]; exact mul_nonneg P.pos.le (Nat.cast_nonneg _)
    refine ⟨by linarith [ih.1],fun a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl|ha
    · have h := ih.2 _ List.mem_cons_self
      rw [P.toLayers.lead] at h
      rw [P.toLayers.lead,P.first,Layers.front_cons]
      simp only [label,Nat.cast_add] at h ⊢
      linarith
    obtain ⟨a,ha₁,rfl⟩ := List.mem_map.mp ha
    rw [Prod.fst_add]
    linarith [ih.2 a ha₁]

def weight (_P : Scheme F ω) (w : List I) := F.M^w.length*Real.exp (2*L.size w)/Rapid.load (L.costs w)
lemma weight_pos (w : List I) : 0 < P.weight w :=
  div_pos (mul_pos (pow_pos F.B.mpos _) (Real.exp_pos _)) (load_pos _)

omit P in
lemma amp_le (hy : y ∈ J) (w : List I) : ‖F.amp w y‖ ≤ ‖L.coeff (F.g y) w‖ := by
  rw [Family.amp,norm_mul,norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (F.small _ hy))

lemma cost {g : I → ℂ} (hg : F.B.Fits g) (w : List I) : ‖L.coeff g w‖ * P.weight w ≤ F.B.weightOf w := by
  rw [weight,← mul_div_assoc,div_le_iff₀ (load_pos _),← mul_assoc,mul_comm (F.B.weightOf _)]
  exact P.toLayers.budget _ hg _

lemma amp (hy : y ∈ J) (w : List I) : ‖F.amp w y‖ * P.weight w ≤ F.B.weightOf w :=
  (mul_le_mul_of_nonneg_right (amp_le hy _) (P.weight_pos _).le).trans (P.cost (F.fits _ hy) _)

lemma boosted (hy : y ∈ J) (w : List I) :
    ‖F.amp w y‖ * P.weight w * Real.exp (P.e*width L w) ≤ Real.exp P.e * F.B.weightOf w := by
  have ht := (P.cost (P.fits _ hy) w)
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (amp_le hy _) (Real.exp_pos _).le) (P.weight_pos _).le).trans ?_
  rw [← coeff_boost,mul_comm _ (Real.exp P.e),mul_assoc]
  exact mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le

end Scheme
end Rapid
end Hilbert16.Transfer.Cluster

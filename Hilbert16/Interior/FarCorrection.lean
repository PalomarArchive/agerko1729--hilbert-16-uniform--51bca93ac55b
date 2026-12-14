module

public import Hilbert16.Interior.FarShape

@[expose] public section

/-! # Exact numerator and pole corrections on an annulus -/

noncomputable section
open Set Metric
namespace Hilbert16.Interior.Poles.Choice
open Scalar Base

variable {m : ℕ} (F : Choice m)

def centerTerm (n : Coeff m) (u : ℂ) := n F.dominant*u^F.dominant.val

def relative (n : Coeff m) (u : ℂ) (j : Fin (m+1)) :=
  if j = F.dominant then 0 else (n j*u^j.val)/F.centerTerm n u

def axis (b : Coeff m) (u : ℂ) (j : Fin (m+1)) := if F.large j then -b j else u

def ratio (b : Coeff m) (u : ℂ) (j : Fin (m+1)) := if F.large j then u/b j else b j/u

def packet (U : Signal m → ℂ) (n b : Coeff m) (u : ℂ) : Input m := (U,F.relative n u,F.ratio b u)

def baseDen (a : ℂ) (b : Coeff m) (u : ℂ) :=
  a*(F.ray.sign:ℂ)^F.degree.val*∏ j : Fin F.degree.val, F.axis b u (index F.degree j)

variable {U : Signal m → ℂ} {n b : Coeff m} {u : ℂ}

theorem top_eq (h : F.centerTerm n u ≠ 0) :
    F.centerTerm n u * F.top (F.packet U n b u) = poly (fun j => n j*U (.num F.ray j)) u := by
  simp only [top,packet,poly,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases he : j = F.dominant
  · simp [he,centerTerm,mul_comm,mul_left_comm,mul_assoc]
  simp only [he,↓reduceIte,relative,← mul_assoc,mul_div_cancel₀ _ h]
  ring

theorem pole_eq (hu : u ≠ 0) (j : Fin (m+1)) (h : F.large j → b j ≠ 0) :
    F.axis b u j * F.localPole (F.packet U n b u) j = u-b j*U (.pole F.ray j) := by
  unfold axis localPole packet ratio
  by_cases he : F.large j
  · simp only [he,↓reduceIte]
    field_simp [h he]; ring
  simp only [ite_eq_right he]
  field_simp

theorem bottom_eq (a : ℂ) (hu : u ≠ 0) (h : ∀ j, F.large j → b j ≠ 0) :
    F.baseDen a b u * F.bottom (F.packet U n b u) =
      (a*U (.leading F.degree))*(F.ray.sign:ℂ)^F.degree.val*
        ∏ j : Fin F.degree.val, (u-b (index F.degree j)*U (.pole F.ray (index F.degree j))) := by
  have he := fun j => F.pole_eq (U := U) (n := n) hu j (h j)
  simp only [← he,Finset.prod_mul_distrib,baseDen,bottom,packet]
  ring

variable {H δ : ℝ}

theorem bounds {u : ℝ} (hu : 0 < u) (hh : 0 < H)
    (hn : Dominant n u H F.dominant)
    (hb : ∀ j, if F.large j then H*u ≤ ‖b j‖ else H*‖b j‖ ≤ u) :
    F.centerTerm n u ≠ 0 ∧ (∀ j, F.large j → b j ≠ 0) ∧
      ‖F.relative n u‖ ≤ H⁻¹ ∧ ‖F.ratio b u‖ ≤ H⁻¹ := by
  have h : ‖(u:ℂ)‖ = u := by simp [abs_of_pos hu]
  have h₁ : F.centerTerm n u ≠ 0 := mul_ne_zero hn.alive (pow_ne_zero _ (by exact_mod_cast hu.ne'))
  have h₂ (j) (hj : F.large j) : b j ≠ 0 :=
    norm_pos_iff.mp ((mul_pos hh hu).trans_le (by simpa [hj] using hb j))
  have he {x y : ℂ} (hy : y ≠ 0) (he : H*‖x‖ ≤ ‖y‖) : ‖x/y‖ ≤ H⁻¹ := by
    rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr hy),le_inv_mul_iff₀ hh]
    exact he
  refine ⟨h₁,h₂,(pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hh.le)).mpr fun j => ?_,
    (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hh.le)).mpr fun j => ?_⟩
  · unfold relative
    split
    · simpa using hh.le
    rename_i hj
    exact he h₁ (by simpa only [centerTerm,norm_mul,norm_pow,h] using hn.small _ hj)
  unfold ratio
  by_cases hj : F.large j
  · rw [ite_eq_left hj]
    exact he (h₂ j hj) (by simpa [hj,abs_of_pos hu] using hb j)
  rw [ite_eq_right hj]
  exact he (by exact_mod_cast hu.ne') (by simpa [hj,abs_of_pos hu] using hb j)

theorem inside (hU : ∀ i, ‖U i-1‖ ≤ δ) (hn : ‖F.relative n u‖ ≤ δ) (hb : ‖F.ratio b u‖ ≤ δ) :
    F.packet U n b u ∈ closedBall (defaultAt m) δ := by
  have h : 0 ≤ δ := (norm_nonneg _).trans hn
  rw [mem_closedBall,Prod.dist_eq,Prod.dist_eq]
  refine max_le ((dist_pi_le_iff h).mpr fun i => ?_) (max_le ?_ ?_)
  · simpa [packet,defaultAt,dist_eq_norm] using hU i
  · simpa [packet,defaultAt] using hn
  simpa [packet,defaultAt] using hb

end Hilbert16.Interior.Poles.Choice

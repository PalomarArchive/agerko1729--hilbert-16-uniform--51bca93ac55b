module

public import Hilbert16.Transfer.Matched.Approach
public import Hilbert16.Transfer.Matched.Stable

@[expose] public section

/-! Subexponential growth of each annular prefactor. -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour.Approach
open Transfer.Sector.Annulus (Grid)
open Added
variable {m n : ℕ} {S : Profile m} {E : Profile n} {β : Amplitudes n}
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] {p : P} {U : Added.Assigned S E β}
  {f : Phase (P × Amps m) (Amps n) → ℂ} {R : ℝ}
  {C : ℝ}
variable {α : Type*} {l : Filter α} {Y κ : α → ℝ} {x : α → Input (P × Amps m) n} {e : α → Bool} {a : α → ℂ}
  {γ : ℝ} (A : Approach l Y κ (fun i => (x i).2.2) γ) {F : Added.Source U p f}
include A

omit [NormedAddCommGroup P] [NormedSpace ℂ P] in
lemma scalarH (G : Grid) (ht : ∀ᶠ i in l,Admissible (e i) C (x i).2.2) :
    Saves l Y 0 (fun i => ‖scalar G (x i).2.2‖) := by
  let t := (G.K+1)*G.s
  have hv : 0 ≤ t := by unfold t; have := G.pos; positivity
  refine (A.width.prod (A.growth hv)).mono (ht.mono (fun i hi => ⟨norm_nonneg _,?_⟩))
  rw [scalar,norm_div,norm_pow,ratio_norm_eq,← Real.exp_nat_mul,div_eq_mul_inv,← Real.exp_neg]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  have hh := mul_nonneg hv (Real.log_nonneg hi.inner.le)
  unfold t at hh ⊢
  push_cast
  linarith

omit [NormedAddCommGroup P] [NormedSpace ℂ P] in
lemma factorH (G : Grid) (ht : ∀ᶠ i in l,Admissible (e i) C (x i).2.2) :
    Saves l Y (G.s*γ) (fun i => ‖factor G (x i).2.2‖) := by
  have he := (A.scalarH G ht).prod (A.delay G.pos.le)
  have hh (v : Site) : ‖factor G v‖ = ‖scalar G v‖*Real.exp (-G.s*(L v).re) := by
    rw [factor,norm_mul,mul_comm]; simp [Complex.norm_exp,Complex.mul_re]
  simpa only [hh] using he

omit A in
lemma formulaH (F : Added.Source U p f) (e : Bool) (κ : ℝ) (x : Input (P × Amps m) n) (k : ℕ) :
    marginH F e κ x k =
    (2+18*‖L x.2.2‖) * ((4*(U.mesh.law.priceK (k+1)*F.budget.T^(k+1))) *
      (Real.exp ((200*Transfer.Sector.Annulus.Site.extra U.G (k+1))*(1+Real.log ‖Q x.2.2‖)) *
        Real.exp (-min (κ-1) (U.G.s*(k+1)*(L x.2.2).re)))) := by
  let B := Added.locus F e x
  have ha : B.aim k κ=min (κ-1) (U.G.s*(k+1)*(L x.2.2).re) := by
    change min _ (_*_* (Q x.2.2-q x.2.2).re) = _
    rw [Q,add_sub_cancel_left]; rfl
  let W := Transfer.Sector.Annulus.Site.extra U.G (k+1)*(100*(1+Real.log ‖Q x.2.2‖))
  have he : 200*Transfer.Sector.Annulus.Site.extra U.G (k+1)*(1+Real.log ‖Q x.2.2‖)=W+W := by unfold W; ring
  rw [he,← ha]
  change _*(4*(U.mesh.law.priceK (k+1)*F.budget.T^(k+1)*Real.exp W)*Real.exp (W-B.aim k κ)) = _
  rw [sub_eq_add_neg,Real.exp_add,Real.exp_add]; ring

lemma driftH (F : Added.Source U p f) (ht : ∀ᶠ i in l,Admissible (e i) C (x i).2.2) (k : ℕ) :
    Saves l Y ((k+1)*(U.G.s*γ)) (fun i => marginH F (e i) (κ i) (x i) k) := by
  have hv := (Saves.const A.size 2).add ((A.reach ht).scale 18)
  have hp := A.grow 1 (mul_nonneg (by norm_num : (0:ℝ)≤200) (Transfer.Sector.Annulus.Site.extra_nonneg U.G (k+1)))
  have hs := A.aim (mul_nonneg U.G.pos.le (by positivity : (0:ℝ) ≤ k+1))
  have he := hv.prod ((hp.prod hs).scale (4*(U.mesh.law.priceK (k+1)*F.budget.T^(k+1))))
  rw [show (k+1)*(U.G.s*γ)=U.G.s*(k+1)*γ by ring]
  simpa only [formulaH] using he

end Hilbert16.Interior.Contour.Approach


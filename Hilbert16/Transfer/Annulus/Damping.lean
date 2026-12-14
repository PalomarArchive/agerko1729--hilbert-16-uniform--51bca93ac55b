module

public import Hilbert16.Transfer.Annulus.Tones

@[expose] public section

/-! Margins for both endpoint powers imply damping of
all combinations of signed powers on the mesh. -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour.Added
open Transfer.Sector.Annulus (Charge Grid Mesh Basic)
variable {m n : ℕ} {S : Profile m} {E : Profile n} {β : Amplitudes n}
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] {p : P} {U : Assigned S E β}
  {f : Phase (P × Amps m) (Amps n) → ℂ} {R : ℝ} {x : Input (P × Amps m) n}
  {e : Bool} {C κ : ℝ} {v : Site}

variable (F : Source U p f) (h : Admissible e C x.2.2) (i : Leg) {t : ℝ} (ht : t∈Icc (0:ℝ) 1)

structure Deep (G : Grid) (C : ℝ) (q : ℂ) : Prop where
  large : 8*(max 1 G.reach) < ‖q‖
  slope : 1+2*G.s*G.K ≤ G.s*C

lemma Deep.far {G : Grid} {q : ℂ} (h : Deep G C q) : 8 < ‖q‖ := by linarith [le_max_left 1 G.reach,h.large]

include h ht

lemma dist_eq (left : Bool) :
    (locus F e x).dist (walk C x.2.2 true i t) left = (distTo (piece C x.2.2 i) left t).re := by
  rw [← distance F h i ht]
  cases left <;> rfl

lemma step_eq (left : Bool) :
    (locus F e x).step (walk C x.2.2 true i t) left = (height x.2.2 (clock x.2.2 (piece C x.2.2 i) t) left).re := by
  rw [(h.along i).height ht,Complex.sub_re,Complex.log_re,Complex.log_re]; rfl

lemma damp (hk : Deep U.G C (q x.2.2)) (left : Bool) :
    let w := walk C x.2.2 true i t
    U.G.K*|(locus F e x).step w left| ≤ (locus F e x).dist w left+U.G.K := by
  dsimp only
  rw [step_eq F h i ht,dist_eq F h i ht]
  let u := (height x.2.2 (clock x.2.2 (piece C x.2.2 i) t) left).re
  let a := U.G.s
  let K := (U.G.K:ℝ)
  have hp : 0 < a := U.G.pos
  have hb : 0 ≤ a*K := mul_nonneg hp.le (Nat.cast_nonneg _)
  have he : 12*K ≤ ‖q x.2.2‖ := by
    have hh := hk.large; change 8*max 1 (12*K) < ‖q x.2.2‖ at hh
    linarith [le_max_right 1 (12*K),le_max_left 1 (12*K)]
  have hv (b : ℝ) (hb : |b|=a*K) : -a*(distTo (piece C x.2.2 i) left t).re + b*u ≤ a*K := by
    have hc : 1+2*|b| ≤ a*C := by rw [hb,← mul_assoc]; exact hk.slope
    have hd : 12*|b| ≤ a*‖q x.2.2‖ := by rw [hb,mul_left_comm]; exact mul_le_mul_of_nonneg_left he hp.le
    have hh := h.layer_bound left i hp hc hd ht
    rw [norm_layer,hb,Real.exp_le_exp] at hh
    exact hh
  change K*|u| ≤ _+K
  apply le_of_mul_le_mul_left _ hp
  rcases le_total 0 u with hu|hu
  · rw [abs_of_nonneg hu]; linarith only [hv (a*K) (abs_of_nonneg hb)]
  rw [abs_of_nonpos hu]; linarith only [hv (-(a*K)) (by rw [abs_neg,abs_of_nonneg hb])]

theorem within (hk : Deep U.G C (q x.2.2)) :
    (locus F e x).Range (walk C x.2.2 true i t) := by
  obtain ⟨ha,hb,hc⟩ := h.walk_range true i ht hk.large
  have hd : 2 < ‖Q x.2.2‖ := by linarith [h.reaches,h.span,hk.far]
  refine ⟨ha,hk.far,hd,hb,hc,fun left => ?_,fun left => damp F h i ht hk left,?_,?_⟩
  · rw [dist_eq F h i ht]; exact ((h.along i).between ht left).re
  · refine (h.log_bound hk.far hb hc).trans ?_
    change 20 + Real.log ‖Q x.2.2‖ ≤ 100*(1+Real.log ‖Q x.2.2‖)
    linarith [Real.log_nonneg (show 1 ≤ ‖Q x.2.2‖ by linarith)]
  change ‖δ x.2.2‖ ≤ 1
  have hs := h.small; unfold width at hs; linarith [principal.small]

end Hilbert16.Interior.Contour.Added

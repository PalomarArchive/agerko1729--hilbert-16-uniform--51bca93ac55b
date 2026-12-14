module

public import Hilbert16.Interior.SectorAmplitude
public import Hilbert16.Transfer.Freeze.Plain
public import Hilbert16.Transfer.Freeze.Pole

@[expose] public section

/-! A slow amplitude is uniformly bounded on the balls in the
remaining variables. Shrinking those balls once controls its
displacement even after multiplication by the truncation order. -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Layout.Canvas
open Transfer AnalyticSeries Generated Moving
variable {α β Y Z : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {i r t : Fin (n+1)} {A B U p M b s : ℝ} {m : Filter β} [m.NeBot]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {J' : Set Z} {g : Y → Z}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  {T : L.Moving m A B U p} {ord : β × ℂ → Y}

variable {P : L.Canvas bg J}
namespace Amplitude
variable (D : P.Amplitude) (hi : D.j ≤ i)
include hi

lemma lower_value (z : Point n Y) : D.value (lowerPoint i z) = D.value z := by
  have hu : Through D.c i := ⟨D.j,hi,D.head⟩
  have he := hu.word_lower z
  rw [word_full hu.support,word_full hu.support] at he
  exact congrArg (· * D.unit z.2) he

lemma ball (h : T.Inputs bg J K ord) (hA : P.SafeBook A) (e : ℝ) :
    ∀ᶠ x in T.points 0 (T.active i e),Bound D.value (lowerPoint i (T.point ord x)) (Real.exp (-T.re i x)) 1 := by
  have hu : Through D.c i := ⟨D.j,hi,D.head⟩
  have he := h.word_halo e (P.positive hA) hu (D.ready hA).buffers
  obtain ⟨C,hC⟩ := h.halo_ord_bound i e D.hol
  have ht := he.norm.mul_const C
  rw [norm_zero,zero_mul] at ht
  apply T.halo_bound
  filter_upwards [hC,ht.eventually_le_const one_pos] with v hv ht
  have hm : weighted D.c = (Catalogue.word i (exponent i D.c) : Point n Y → ℂ) :=
    funext fun w => (word_full hu.support w).symm
  unfold value
  rw [hm,norm_mul]
  exact ⟨(hu.word_hol _).mul (hv.1.comp_of_eq analyticAt_snd rfl),
    (mul_le_mul_of_nonneg_left hv.2 (norm_nonneg _)).trans ht⟩

end Amplitude

lemma order_bound (h : T.Inputs bg J K ord) (hA : 0 < A) (hr : L.dep r) (hi : L.child r ≤ i)
    (hg : AnalyticOnNhd ℂ (bg r) J) (ρ e : ℝ) :
    ∃ D ≥ (0:ℝ),∀ᶠ x in T.points 0 (T.active i e),1+2*(ρ*‖T.Z r x‖) ≤ Real.exp (D*(1+T.re i x)) := by
  obtain ⟨C,hC,hc⟩ := h.halo_affine i e hA (fun _ he => (L.coeff_le_child he).trans hi) hg
  let R := 1+2*|ρ|
  refine ⟨|R|+C,by positivity,?_⟩
  filter_upwards [(T.halo_iff _ _ _).mp hc,h.active_balanced i e,
    ((T.re_large i 0).eventually_ge_atTop 0).filter_mono (T.active_zone i e 0)] with x hx hz hp
  let u := 1+T.re i x
  have hu : 1 ≤ u := le_add_of_nonneg_right hp
  have h₁ : 1 ≤ Real.exp (C*u) := Real.one_le_exp (mul_nonneg hC (zero_le_one.trans hu))
  have h₂ : ‖T.Z r x‖ ≤ Real.exp (C*u) := by
    change ‖(T.point ord x).1 r‖ ≤ _
    rw [← hz.depScale hr hi,depScale,Complex.norm_exp,Real.exp_le_exp]
    exact (le_abs_self _).trans (hx _ (mem_closedBall_self (Real.exp_pos _).le)).2
  rw [add_mul,Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Gevrey.constant_exp R hu) (Real.exp_pos _).le)
  have he := mul_le_mul (le_abs_self ρ) h₂ (norm_nonneg _) (abs_nonneg _)
  unfold R
  linarith only [h₁,he]

end Hilbert16.Flags.Layout.Canvas

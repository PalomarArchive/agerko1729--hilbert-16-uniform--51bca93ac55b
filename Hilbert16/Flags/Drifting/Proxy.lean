module

public import Hilbert16.Flags.Drifting.Wide
public import Hilbert16.Flags.Drifting.Shape
public import Hilbert16.Dynamic.Slab

@[expose] public section

/-! Estimates for the adjusted large-slope proxy on a moving test. -/

noncomputable section
open Filter Function Set Topology Asymptotics
open scoped Classical
namespace Hilbert16.Flags.Layout
open CauchyGreen
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {i : Fin (n+1)} {a : α} {b : Fin (n+1) → ℂ → ℂ} {z : ℂ} {B W Y K : ℝ}

def WideDecay (L : Layout f l n) (a : α) (b : Fin (n+1) → ℂ → ℂ) (B W Y : ℝ) : Prop :=
  ∀ i z, z ∈ L.angularStrip a b i B W → L.baseError b i z ≤ Y * |z.im|^3

private lemma cubic {u v D C E : ℝ} (hK : 0 < K) (hC : 0 < C) (hW : 0 < W) (hD : 1 ≤ D)
    (he : Real.exp u ≤ 2*D) (hv : |v| ≤ W/D) (ht : E ≤ C*D*|v|^3)
    (h : max (2*C*W^3/K) (4*C*W^3) ≤ D) : E ≤ K*Real.exp (-u) ∧ E ≤ D/4 := by
  have hd : 0 < D := by linarith
  have hh : E ≤ C*W^3/D^2 := calc
    _ ≤ C*D*|v|^3 := ht
    _ ≤ C*D*(W/D)^3 := by gcongr
    _ = _ := by field_simp
  have h₁ := (div_le_iff₀ hK).mp (le_trans (le_max_left _ _) h)
  have h₂ := (le_max_right _ _).trans h
  constructor
  · rw [Real.exp_neg,← div_eq_mul_inv]
    refine (hh.trans ?_).trans (div_le_div_of_nonneg_left hK.le (Real.exp_pos _) he)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right h₁ hd.le]
  refine hh.trans ((div_le_iff₀ (by positivity)).mpr ?_)
  nlinarith only [mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) hD) hd.le,h₂]

structure WideBounds (L : Layout f l n) (a : α) (b : Fin (n+1) → ℂ → ℂ)
    (i : Fin (n+1)) (K : ℝ) (z : ℂ) : Prop where
  smooth : ContDiffAt ℝ 2 (L.path a b i) z
  defect : ‖dbar (L.path a b i) z‖ ≤ K*Real.exp (-z.re)
  slope : ‖fderiv ℝ (L.path a b i) z‖ ≤ 2*L.rate a b i z.re
  real : |(L.path a b i z).re-L.realPath a b i z.re| ≤ 1/4
  imag : |(L.path a b i z).im-z.im*L.rate a b i z.re| ≤ 1/4

theorem drift_wide [l.NeBot] (L : Layout f l n) (B W Y : ℝ) (hK : 0 < K) (i : Fin (n+1)) :
    ∀ᶠ a in l, ∀ b, L.Drifting a b B W Y → L.WideDecay a b B W Y →
      ∀ z ∈ L.angularStrip a b i B W,L.WideBounds a b i K z := by
  let R := L.driftRay B W Y
  let w := R.strip i W
  have h : R.SmoothSlab w i := L.driftSmoothSlab le_rfl i
  obtain ⟨C,hC,he⟩ := h.defect_bound
  let c := C*max 1 Y
  have hc : 0 < c := mul_pos hC (lt_max_of_lt_left zero_lt_one)
  have hv := (h.smooth.angular _ h.width h.controlled).value
  have hr := (hv.real_error h.width).abs.eventually_le_const (show |(0:ℝ)| < 1/4 by norm_num)
  have hi := (hv.angle_error h.width).abs.eventually_le_const (show |(0:ℝ)| < 1/4 by norm_num)
  have hh : ∀ᶠ p in slab (L.driftPackets B W Y) w,
      L.WideDecay (R.anchor p.1) (R.test p.1) B W Y → L.WideBounds (R.anchor p.1) (R.test p.1) i K (R.site p) := by
    filter_upwards [slab_width,he,h.vertical_bound,h.regular,hr,hi,slab_fst.eventually (R.slow_floor i),
      slab_fst.eventually (h.smooth.rates i).logRate.lower,slab_fst.eventually
        ((h.smooth.D_grows i).eventually_ge_atTop (max 1 (max (2*c*W^3/K) (4*c*W^3))))] with p hs he h₁ hp hr hi hf hd ht hx
    obtain ⟨hd₁,ht⟩ := max_le_iff.mp ht
    have hu : R.site p ∈ L.angularStrip (R.anchor p.1) (R.test p.1) i B W := by
      simp only [angularStrip,closedRegion,mem_ofPred_eq,Ray.site,point_im,point_re]
      exact ⟨p.1.2.2.2,hs⟩
    have hh := hx i _ hu
    rw [Ray.site,point_im] at hh
    have hbar : ‖R.defect i p‖ ≤ c*R.D i p.1*|p.2|^3 := calc
      _ ≤ _ := he
      _ ≤ C*R.D i p.1*(max 1 Y * |p.2|^3) :=
        mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)))
          (mul_nonneg hC.le (by linarith))
      _ = _ := by unfold c; ring
    obtain ⟨h₂,h₃⟩ := cubic (u := R.height p.1) hK hc p.1.2.1.2.positive hd₁ (by linarith) hs hbar ht
    have hnorm : ‖fderiv ℝ (R.logPath i p) (R.site p)‖ ≤ 2*R.D i p.1 := by
      unfold Ray.defect at h₃
      linarith [opNorm_vertical (R.logPath i p) (R.site p)]
    refine ⟨hp i le_rfl,?_,?_,?_,?_⟩ <;> simp only [Ray.site,point_im,point_re]
    · exact h₂
    · exact hnorm
    · exact hr
    exact hi
  filter_upwards [L.driftPackets_iff.mp (slab_iff.mp hh)] with a hh b hb hd z hz
  have hu := hh b hb _ hz.1 _ hz.2 hd
  change L.WideBounds a b i K (point z.re z.im) at hu
  rwa [point_re_im] at hu

end Hilbert16.Flags.Layout

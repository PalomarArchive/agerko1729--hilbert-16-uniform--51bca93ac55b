module

public import Hilbert16.Flags.Zone.Bounds
public import Hilbert16.Flags.Zone.Correction

@[expose] public section

/-! Stability of the whole buffered region, including its side. -/

noncomputable section
open Function Filter Set Topology Asymptotics
namespace Hilbert16.Flags.Layout.TargetFamily
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B A p q : ℝ} {i : Fin (n+1)} {d : ℕ} {P U : L.TargetFamily m B (Y := Y)}
  (h : P.ZoneBounds i A p q d) {δ : β → ℝ}
include h

lemma ZoneBounds.side_difference (hq : 0 ≤ q)
    (ha : U.anchor = P.anchor) (hp : U.place = P.place)
    (hb : ∀ j,L.dep j → (fun x => U.background x j (U.place x) - P.background x j (P.place x)) =O[m] δ)
    (hd : Tendsto (P.speed i * δ) m (𝓝 0)) :
    (U.side i A q - P.side i A q) =O[m] (P.weight i * (P.speed i * δ)) := by
  have hv (j) (hj : j ≤ i) := (h.forward.difference ha hp hb hd hj).trans (h.forward.smaller hj)
  have he (j) (hj : j ≤ i) := exp_change (h.amplitude j hj) (hv j hj) hd
  have hc := correction_change hq h.large (h.amplitude i le_rfl) (hv i le_rfl) hd
  have hu := IsBigO.sum (s := Finset.Iio i) fun j hj => he j (Finset.mem_Iio.mp hj).le
  refine (((he i le_rfl).sub (hu.const_mul_left (A:ℂ))).sub hc).congr_left fun x => ?_
  simp only [Pi.sub_apply,comp_apply,side,sideFn,path,Finset.sum_apply,Finset.sum_sub_distrib]
  ring

lemma ZoneBounds.height_loss (ht : Tendsto (fun x => (P.place x).im) m (𝓝 0)) :
    Tendsto (P.speed i^(d+1) * (P.speed i * (fun x => |(P.place x).im|^(d+3)))) m (𝓝 0) := by
  let v := fun x => |(P.place x).im|
  have hv : (fun x => (v x * P.speed i x)^(d+2)) =O[m] (fun _ => (1:ℝ)) := by
    refine IsBigO.of_bound (2^(d+2)) ?_
    filter_upwards [h.width,(h.forward.grows i).eventually_ge_atTop 0] with x hw hs
    have hh : 0 ≤ v x * P.speed i x := mul_nonneg (abs_nonneg _) hs
    rw [norm_one,mul_one,Real.norm_of_nonneg (pow_nonneg hh _)]
    exact pow_le_pow_left₀ hh hw.le _
  have hh : (P.speed i^(d+1) * (P.speed i * (fun x => |(P.place x).im|^(d+3)))) =O[m] v := by
    refine ((hv.mul (isBigO_refl v m)).congr_right fun _ => one_mul _).congr_left fun x => ?_
    simp only [Pi.pow_apply,Pi.mul_apply,v,mul_pow,pow_add]
    ring
  exact hh.trans_tendsto (by simpa using ht.abs)

omit h in
private lemma side_survives {a b : ℂ} {t W R x C : ℝ}
    (ht : 0 < t) (hW : 0 < W) (hr : R*W ≤ a.re*t)
    (he : ‖b-a‖ ≤ C * |W*x|) (hc : C*|t*x| < R) : 0 < b.re := by
  rw [abs_mul,abs_of_pos hW] at he
  rw [abs_mul,abs_of_pos ht] at hc
  have hu : a.re - b.re ≤ ‖b-a‖ := by
    rw [norm_sub_rev]; exact Complex.re_le_norm (a-b)
  have hh : (a.re-b.re)*t < a.re*t := calc
    _ ≤ C * (W*|x|) * t := mul_le_mul_of_nonneg_right (hu.trans he) ht.le
    _ = C * (t*|x|) * W := by ring
    _ < R*W := mul_lt_mul_of_pos_right hc hW
    _ ≤ _ := hr
  linarith [lt_of_mul_lt_mul_right hh ht.le]

theorem ZoneBounds.robust (hq : 0 ≤ q) (hpq : p < q)
    (ha : U.anchor = P.anchor) (hp : U.place = P.place)
    (hs : U.speed i =ᶠ[m] P.speed i)
    (hb : ∀ j,L.dep j → (fun x => U.background x j (U.place x) - P.background x j (P.place x)) =O[m] δ)
    (hd : Tendsto (P.speed i^(d+1) * (P.speed i * δ)) m (𝓝 0)) :
    ∀ᶠ x in m,U.place x ∈ L.strictZone (U.anchor x) (U.background x) A B q i := by
  have hk := zoneReserve_pos (d := d) hpq
  have hu : (P.speed i * δ) =O[m] (P.speed i^(d+1) * (P.speed i * δ)) := by
    refine IsBigO.of_bound' ?_
    filter_upwards [(h.forward.grows i).eventually_ge_atTop 1] with x hx
    change _ ≤ ‖P.speed i x^(d+1) * (P.speed i * δ) x‖
    rw [norm_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) ((one_le_pow₀ hx).trans (le_abs_self _))
  have ht := hu.trans_tendsto hd
  have hf := h.forward.difference ha hp hb ht le_rfl
  have he := ((isBigO_refl (P.speed i^(d+1)) m).mul hf.norm_left).trans_tendsto hd
  obtain ⟨C,hC⟩ := (h.side_difference hq ha hp hb ht).bound
  have hh : Tendsto (fun x => C*|(P.speed i^(d+1) * (P.speed i * δ)) x|) m (𝓝 0) := by
    simpa only [abs_zero,mul_zero] using hd.abs.const_mul C
  filter_upwards [U.lower,hs,h.width,h.angle,h.cosine,h.reserve,hC,hh.eventually_lt_const hk,
    he.eventually_lt_const hk,(h.forward.grows i).eventually_gt_atTop 0] with x hl hs hw hv hc hr hC hh he ht
  have hD := pow_pos ht (d+1)
  have hy : 0 < (U.side i A q x).re := side_survives hD (Real.exp_pos _) hr hC hh
  have hz : |(U.path i x).im| < Real.pi/2 := by
    have hθ := (cos_right_angle (abs_nonneg _) hv).2
    rw [Real.cos_abs] at hθ
    have hd : ‖U.path i x - P.path i x‖ < Real.cos (P.path i x).im := by
      apply lt_of_mul_lt_mul_left _ hD.le
      exact he.trans_le (hc.trans_eq (mul_comm _ _))
    have ht : |(U.path i x).im-(P.path i x).im| ≤ ‖U.path i x-P.path i x‖ :=
      Complex.abs_im_le_norm (U.path i x-P.path i x)
    linarith [abs_sub_abs_le_abs_sub (U.path i x).im (P.path i x).im]
  have hw' : |(U.place x).im| * U.speed i x < 2 := by rwa [hs,hp]
  exact ⟨⟨⟨hl,hw'.le,hz.le⟩,hy.le⟩,hz,hy,hw'⟩
end Hilbert16.Flags.Layout.TargetFamily

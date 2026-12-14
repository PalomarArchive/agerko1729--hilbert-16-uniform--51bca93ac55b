module

public import Hilbert16.Realization.Test

@[expose] public section

/-! Ordering and the side correction on a fixed test, for every
subsequently chosen positive angular margin. -/

noncomputable section

namespace Hilbert16.Flags.Layout.TestPath

open Set Filter Topology Defects Gluing

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {M A B U p : ℝ}
  (D : L.TestPath a b A B U p drift) {i j : Fin (n+1)} {z : ℂ} {u ε δ : ℝ}

def sector (_D : L.TestPath a b A B U p drift) (i : Fin (n+1)) := {z | L.FirstSector a b B 2 i z}

def margin (_D : L.TestPath a b A B U p drift) (i : Fin (n+1)) (z : ℂ) :=
  L.rate a b i z.re * L.cosine a b i z

def logRate (i : Fin (n+1)) := rateOf (S := Ici (-B)) (L.realPath a b i) (D.rates i)
def gapRate (h : j < i) := rateOf (S := Ici (-B)) (L.realPath a b i-L.realPath a b j) (D.gaps _ _ h)

lemma rate_eq (hj : j < i) (hu : -B ≤ u) :
    (D.gapRate hj).speed u = L.rate a b i u - L.rate a b j u :=
  ((D.rates _ _ hu).first.sub (D.rates _ _ hu).first).deriv

include D

lemma rate_pos (i) (hu : -B ≤ u) : 0 < L.rate a b i u := (D.logRate i).speed_pos hu

lemma rate_lt (hj : j < i) (hu : -B ≤ u) : L.rate a b j u < L.rate a b i u := by
  have h := (D.gapRate hj).speed_pos hu
  rw [D.rate_eq hj hu] at h
  exact sub_pos.mp h

lemma sector_mono (hj : j ≤ i) : D.sector i ⊆ D.sector j := by
  rcases hj.eq_or_lt with rfl | hj
  · exact Subset.rfl
  intro z hz
  exact ⟨hz.1,(mul_le_mul_of_nonneg_left (D.rate_lt hj hz.1).le (abs_nonneg _)).trans hz.2.1,
    ((D.strip i z hz).phases j hj).le.trans hz.2.2⟩

lemma nonneg (hz : z ∈ D.sector i) : 0 ≤ L.reScale a b i z := by
  rw [reScale,Complex.exp_re]
  exact mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc (abs_le.mp hz.2.2))

lemma order_cost_of (hj : j < i) (he : 0 < ε) (hd : 0 < δ) (hz : z ∈ D.sector i)
    (hm : ε ≤ D.margin i z)
    (hf : 32*(1+1/ε)/δ * (D.gapRate hj).val z.re ^ 2 ≤ Real.exp (1 * (D.gapRate hj).val z.re)) :
    L.reScale a b j z ≤ δ * L.reScale a b i z := by
  let F := D.gapRate hj
  have hp := D.strip i z hz
  have hq := D.strip j z (D.sector_mono hj.le hz)
  have h := (hp.phases _ hj).ratio he (D.rate_pos i hz.1) (D.rate_lt hj hz.1).le hm
  have hc : 0 ≤ L.cosine a b i z := Real.cos_nonneg_of_mem_Icc (abs_le.mp hz.2.2)
  change _ * F.val z.re ^ 2 ≤ Real.exp (1 * F.val z.re) at hf
  rw [one_mul,div_mul_eq_mul_div,div_le_iff₀ hd] at hf
  have h₁ : 1 + (L.rate a b i z.re - L.rate a b j z.re) / ε ≤ (1+1/ε)*F.val z.re^2 := by
    rw [← D.rate_eq hj hz.1]
    change 1 + F.speed z.re / ε ≤ _
    have hs := div_le_div_of_nonneg_right (F.upper_sq hz.1) he.le
    have hl : 1 ≤ F.val z.re ^ 2 := one_le_pow₀ (by linarith [F.large _ hz.1])
    rw [add_mul,one_mul,one_div_mul_eq_div]
    exact add_le_add hl hs
  let Z := Real.exp (L.realPath a b j z.re)
  have hz' : 0 < Z := Real.exp_pos _
  have heq : Real.exp (F.val z.re) * Z = Real.exp (L.realPath a b i z.re) := by
    change Real.exp (L.realPath a b i z.re - L.realPath a b j z.re) * Real.exp _ = _
    rw [← Real.exp_add,sub_add_cancel]
  calc
    _ ≤ 2 * Z * L.cosine a b j z := hq.amplitude.2
    _ ≤ 2 * Z * (8 * (1 + (L.rate a b i z.re - L.rate a b j z.re)/ε) * L.cosine a b i z) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ 2 * Z * (8 * ((1+1/ε) * F.val z.re ^ 2) * L.cosine a b i z) := by gcongr
    _ ≤ δ * (Real.exp (L.realPath a b i z.re) / 2 * L.cosine a b i z) := by
      rw [← heq]
      linarith only [mul_le_mul_of_nonneg_right hf (mul_nonneg hz'.le hc)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hp.amplitude.1 hd.le

lemma order_cost (hj : j < i) (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ z in far (D.sector i), ε ≤ D.margin i z → L.reScale a b j z ≤ δ * L.reScale a b i z := by
  have ht := (PointRate.grows (D.gaps i j hj)).eventually (poly_exp (32*(1+1/ε)/δ) 2 one_pos)
  obtain ⟨R,hR⟩ := eventually_atTop.mp ht
  exact eventually_far.mpr ⟨R,fun z hz hr hm => D.order_cost_of hj he hd hz hm (hR _ hr)⟩

lemma correction_cost_of (i : Fin (n+1)) (he : 0 < ε) (hd : 0 < δ) (hz : z ∈ D.sector i)
    (hm : ε ≤ D.margin i z) (e : ℝ) (he' : 2 ≤ e)
    (hh : 4/(ε*δ) * L.realPath a b i z.re ^ (9/8:ℝ) ≤ L.realPath a b i z.re ^ (2:ℝ)) :
    ‖correction e (L.path a b i z)‖ ≤ δ * L.reScale a b i z := by
  let x := L.realPath a b i z.re
  let w := L.path a b i z
  have hx : 16 ≤ x := (D.rates _ _ hz.1).large
  have hpos : 0 < L.cosine a b i z := pos_of_mul_pos_right (he.trans_le hm) (D.rate_pos _ hz.1).le
  rw [Real.rpow_two,div_mul_eq_mul_div,div_le_iff₀ (mul_pos he hd)] at hh
  have hh' : 4 * L.rate a b i z.re ≤ x ^ 2 * (ε * δ) := by
    exact (mul_le_mul_of_nonneg_left (D.rates i _ hz.1).upper (by norm_num)).trans hh
  have hl : x/2 ≤ ‖w‖ := by
    have := (abs_le.mp (D.strip i z hz).real_error).1
    change -1 ≤ w.re - x at this
    linarith [Complex.abs_re_le_norm w,le_abs_self w.re]
  have hn : (x/2)^2 ≤ ‖w‖^e := by
    refine (pow_le_pow_left₀ (by linarith) hl 2).trans ?_
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) he'
  have hu : 1 ≤ δ * L.cosine a b i z * (x/2)^2 := by
    apply le_of_mul_le_mul_left _ he
    unfold margin at hm
    linarith [mul_le_mul_of_nonneg_right hh' hpos.le]
  have hn' := hu.trans (mul_le_mul_of_nonneg_left hn (mul_pos hd hpos).le)
  change ‖correction e w‖ ≤ δ * (Complex.exp w).re
  have hw : 0 < ‖w‖ := by linarith
  rw [norm_correction e hw,div_le_iff₀ (Real.rpow_pos_of_pos hw _),Complex.exp_re,Complex.norm_exp]
  change 1 ≤ δ * Real.cos w.im * ‖w‖ ^ e at hn'
  linarith only [mul_le_mul_of_nonneg_left hn' (Real.exp_pos w.re).le]

lemma correction_cost (i : Fin (n+1)) (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ z in far (D.sector i), ε ≤ D.margin i z → ∀ e ≥ (2:ℝ),
      ‖correction e (L.path a b i z)‖ ≤ δ * L.reScale a b i z := by
  have ht := (PointRate.grows (D.rates i)).eventually
    (rpow_major (4/(ε*δ)) (by norm_num : (9/8:ℝ)<2))
  obtain ⟨R,hR⟩ := eventually_atTop.mp ht
  exact eventually_far.mpr ⟨R,fun z hz hr hm e he' => D.correction_cost_of i he hd hz hm e he' (hR _ hr)⟩

end Hilbert16.Flags.Layout.TestPath

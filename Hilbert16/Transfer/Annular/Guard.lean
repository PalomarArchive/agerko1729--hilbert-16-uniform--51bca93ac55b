module

public import Hilbert16.Transfer.Annular.Growth
public import Hilbert16.Transfer.Annular.Upgrade

@[expose] public section

/-! In the inner sector the square of the logarithm dominates
the angular speed. Its reciprocal is a holomorphic multiplier. -/

noncomputable section

namespace Hilbert16.Flags.Layout.TestPath

open Set Filter Topology

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  (D : L.TestPath a b A B U p drift) {i j : Fin (n+1)} {z : ℂ} {ε : ℝ}

lemma sector_outer (hz : z ∈ D.sector i) : z ∈ (D.band i).O := by
  rw [D.outer]
  have hm := (D.shape i).at_height hz.1
  have hh := (D.strip_mem hz).2
  have ht := (hm.turn.compare rightAngle_mem ⟨abs_nonneg _,hh⟩).1
  rw [(D.shape i).phase_even hz.1 hh,Layout.phase,point_re_im] at ht
  exact ⟨by linarith [hz.1],(ht.mp hz.2.2).trans_lt (hm.interval.2.2.trans_le hm.turn.end_le)⟩

def guard (i : Fin (n+1)) (z : ℂ) := (16 * (D.band i).ψ z ^ 2)⁻¹

lemma guard_norm (i z) : ‖D.guard i z‖ = (16 * ‖(D.band i).ψ z‖^2)⁻¹ := by
  rw [guard,norm_inv,norm_mul,norm_pow]; norm_num

lemma guard_base (hz : z ∈ D.sector i) :
    1 ≤ 16 * ‖(D.band i).ψ z‖^2 ∧ 4*L.rate a b i z.re ≤ 16 * ‖(D.band i).ψ z‖^2 ∧
    ‖(D.band i).ψ z‖ ≤ 4 * L.rate a b i z.re := by
  have h := D.strip i z hz
  let X := L.realPath a b i z.re
  let w := (D.band i).ψ z
  have herr := (D.band i).log_error (D.sector_outer hz)
  rw [D.log] at herr
  have hr := (Complex.abs_re_le_norm _).trans herr
  have hj := (Complex.abs_im_le_norm _).trans herr
  rw [Complex.sub_re] at hr
  rw [Complex.sub_im] at hj
  have he : |w.re-X| ≤ 2 := by
    unfold w X
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hr).1,(abs_le.mp hr).2,(abs_le.mp h.real_error).1,(abs_le.mp h.real_error).2]
  have ht : 16 ≤ X := (D.rates _ _ hz.1).large
  have hi : |w.im| ≤ 3 := by
    unfold w
    linarith [hz.2.2,Real.pi_le_four,abs_sub_abs_le_abs_sub ((D.band i).ψ z).im (L.path a b i z).im]
  have hw : 0 ≤ w.re := by linarith [(abs_le.mp he).1]
  have hp : X/2 ≤ ‖w‖ := by linarith [(abs_le.mp he).1,Complex.abs_re_le_norm w,le_abs_self w.re]
  have hu := norm_add_le (w.re:ℂ) ((w.im:ℂ)*Complex.I)
  rw [Complex.re_add_im,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hw,Real.norm_eq_abs,Complex.norm_I,mul_one] at hu
  have hl : X/2 ≤ L.rate a b i z.re := (D.rates _ _ hz.1).lower
  have hh : L.rate a b i z.re ≤ X^2 := (D.logRate _).upper_sq hz.1
  change 1 ≤ 16*‖w‖^2 ∧ _ ≤ 16*‖w‖^2 ∧ ‖w‖ ≤ _
  have ho := pow_le_pow_left₀ (by linarith : 0 ≤ X/2) hp 2
  exact ⟨by nlinarith,by linarith,by linarith [(abs_le.mp he).2]⟩

lemma guard_inner (hz : z ∈ D.sector i) :
    ‖D.guard i z‖ ≤ 1 ∧ |z.im|^2 ≤ 1024*‖D.guard i z‖ := by
  obtain ⟨h,h',h''⟩ := D.guard_base hz
  rw [D.guard_norm,inv_le_one₀ (by linarith),← div_eq_mul_inv,le_div_iff₀ (by linarith)]
  have ht : |z.im| * ‖(D.band i).ψ z‖ ≤ 8 := by linarith [mul_le_mul_of_nonneg_left h'' (abs_nonneg z.im),hz.2.1]
  exact ⟨h,by linarith [pow_le_pow_left₀ (by positivity) ht 2]⟩

lemma guard_hol (hz : z ∈ D.zone i) : AnalyticAt ℂ (D.guard i) z := by
  let P := D.band i
  have h := (D.guard_base (D.zone_sector _ hz)).1
  have hn : (D.band i).ψ z ≠ 0 := by rintro he; rw [he,norm_zero] at h; norm_num at h
  have ha := P.log_smooth.2.analyticAt (P.innerOpen.mem_nhds (P.W_inner hz))
  exact (analyticAt_const.mul (ha.pow 2)).inv (mul_ne_zero (by norm_num) (pow_ne_zero _ hn))

lemma guard_outer (hs : z ∈ D.sector i) (hz : z ∈ D.rim i) : ‖D.guard i z‖ ≤ |z.im| := by
  obtain ⟨h,h',_⟩ := D.guard_base hs
  have he := D.rim_breadth hz
  rw [D.guard_norm,← one_div,div_le_iff₀ (by linarith)]
  unfold breadth at he
  linarith [mul_le_mul_of_nonneg_left h' (abs_nonneg z.im)]

end Hilbert16.Flags.Layout.TestPath

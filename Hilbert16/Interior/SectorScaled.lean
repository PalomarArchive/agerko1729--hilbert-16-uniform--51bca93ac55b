module

public import Hilbert16.Interior.SectorBand
public import Hilbert16.Interior.SectorSmooth

@[expose] public section

/-! # Inverse-power smoothing with a variable leading unit -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace Canvas
open Moving Sector
variable {r i t : Fin (n+1)} (P : L.Canvas bg J) {V : Point n Y → ℂ}
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}

open Gevrey
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] {K' : Set Z} {g : Y → Z}
    {H : ℕ → Z → ℂ} (D : Carrier J) (F : Relative.Column K' H) {δ : ℝ}
    (ha : AnalyticOnNhd ℂ g J) (hg : MapsTo g J K')

namespace Carrier
def scaled (H : ℕ → Z → ℂ) (g : Y → Z) (j : ℕ) (y : Y) := H j (g y)*(D.val y)⁻¹^j
def base (C : ℝ) := C/(D.rate/2)

theorem inverse_size {y : Y} (hy : y ∈ J) : ‖(D.val y)⁻¹‖ ≤ (D.rate/2)⁻¹ := by
  rw [norm_inv]
  exact inv_anti₀ (half_pos D.pos) (D.lower hy)

def data : Relative.Column J (D.scaled H g) where
  C := F.C
  K := D.base F.K
  pref := F.pref
  base := div_nonneg F.base (half_pos D.pos).le
  hol j y hy := ((F.hol _ _ (hg hy)).comp (ha y hy)).mul (((D.analytic _ hy).inv (D.ne hy)).fun_pow _)
  bound j y hy := by
    rw [scaled,norm_mul,norm_pow]
    refine (mul_le_mul (F.bound j _ (hg hy)) (pow_le_pow_left₀ (norm_nonneg _) (D.inverse_size hy) j)
      (by positivity) (major_nonneg F.pref F.base j)).trans_eq ?_
    unfold major Carrier.base; rw [div_eq_mul_inv F.K,mul_pow]; ring

omit [NormedAddCommGroup Z] [NormedSpace ℂ Z] in
theorem scale_zero : D.scaled H g 0 = H 0 ∘ g := by funext; simp [scaled]

omit [NormedAddCommGroup Z] [NormedSpace ℂ Z] in
theorem smooth_eq (w : Point n Y) :
    smooth t δ (D.scaled H g) w = Relative.approx (δ*‖w.1 t‖) H ((D.arg t w)⁻¹,g w.2) := by
  unfold smooth SmallSlope.cutoff Relative.approx
  congr 1
  funext j
  simp only [jets,Relative.jets,scaled,arg,mul_inv_rev,mul_pow]
  ring

include ha hg in
lemma scaled_near [CompleteSpace Z] (ho : IsOpen K') (y : Y) (hy : y ∈ J) :
    ∀ᶠ z in 𝓝 y,∀ k,AnalyticAt ℂ (D.scaled H g k) z ∧
      ‖D.scaled H g k z‖ ≤ major (2*F.C) (3/2*D.base F.K) k := by
  have h₁ := (D.analytic _ hy).inv (D.ne hy)
  have hb : ‖(D.val y)⁻¹‖ < 3/2*(D.rate/2)⁻¹ :=
    (D.inverse_size hy).trans_lt (by linarith [inv_pos.mpr (half_pos D.pos)])
  filter_upwards [(ha _ hy).eventually_analyticAt,(ha _ hy).continuousAt.eventually (ho.mem_nhds (hg hy)),
    h₁.eventually_analyticAt,h₁.continuousAt.norm.eventually_lt continuousAt_const hb] with z hz hu hv hs k
  refine ⟨((F.hol _ _ hu).comp hz).mul (hv.fun_pow _),?_⟩
  rw [scaled,norm_mul,norm_pow]
  refine (mul_le_mul (F.bound k _ hu) (pow_le_pow_left₀ (norm_nonneg _) hs.le k)
    (by positivity) (major_nonneg F.pref F.base k)).trans ?_
  have he : major F.C F.K k * (3/2*(D.rate/2)⁻¹)^k = major F.C (3/2*D.base F.K) k := by
    unfold major Carrier.base
    rw [div_eq_mul_inv F.K,mul_pow,mul_pow,mul_pow]
    ring
  rw [he]
  have hp := major_nonneg F.pref (show 0 ≤ 3/2*D.base F.K from
    mul_nonneg (by norm_num) (div_nonneg F.base (half_pos D.pos).le)) k
  unfold major at hp ⊢
  linarith

include ha hg in
theorem supported [CompleteSpace Z] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] (ht : L.dep t) (hr : P.Ready (L.coeff t))
    (hb : AnalyticOnNhd ℂ (bg t) J) (hd : 0 < δ) (hδ : D.base F.K * δ ≤ 1/4) (ho : IsOpen K') :
    P.Normal (smooth t δ (D.scaled H g)) t.isLt.le (H 0 ∘ g) := by
  have hn : t ≠ 0 := ((Fin.zero_le _).trans_lt (L.child_lt ht)).ne'
  have hp := P.smooth_normal (D.data F ha hg) ht (le_prev (L.child_lt ht)) (prev_lt hn) hd hδ hr hb (D.scaled_near F ha hg ho)
  rw [D.scale_zero] at hp
  exact hp.lower hn

theorem order (ht : T.Inputs bg J K ord) (hd : 0 < δ) (hδ : D.base F.K * δ ≤ 1/4) :
    ∀ᶠ x in T.points 0 (T.zone t), Order (D.base F.K) δ (T.modulus t x) ∧
      F.K/‖T.eval ord (D.arg t) x‖ ≤ D.base F.K / T.modulus t x := by
  have he := (T.re_large t 0).const_mul_atTop hd
  filter_upwards [he.eventually_ge_atTop 8,(ht.band.higher (Fin.zero_le t)).mem] with x hx hy
  rw [T.modulus_eq]
  have ha := (le_abs_self _).trans (Complex.abs_re_le_norm (T.Z t x))
  have hZ : 0 < ‖T.Z t x‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  refine ⟨⟨hd,div_nonneg F.base (half_pos D.pos).le,hδ,hx.trans (mul_le_mul_of_nonneg_left ha hd.le)⟩,?_⟩
  change F.K/‖D.val (ord x)*T.Z t x‖ ≤ _
  rw [norm_mul,Carrier.base,div_div]
  exact div_le_div_of_nonneg_left F.base (mul_pos (half_pos D.pos) hZ)
    (mul_le_mul_of_nonneg_right (D.lower (ht.subset hy)) hZ.le)

end Carrier
end Canvas
end Hilbert16.Flags.Layout

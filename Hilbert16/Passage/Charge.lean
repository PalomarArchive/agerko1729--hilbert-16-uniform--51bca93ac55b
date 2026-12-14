module

public import Hilbert16.CauchyGreen.Region
public import Hilbert16.Defects.Gluing

@[expose] public section

/-! A fixed left end suffices along one path. The relevant part of every
support eventually lies beyond any prescribed real height. -/

noncomputable section

namespace Hilbert16.CauchyGreen.Band.Bounds

open Set Filter Topology Maximum Expansion

variable {P : Band} {L : Level} (A : P.Bounds L.G) {z : ℂ} {d y : ℝ}

def budget := A.setting.prefactor correctionConstant A.C

theorem direct_of_rate (hz : z ∈ P.O) (hb : P.b < z.re)
    (hr : ∀ᶠ u : ℝ in atTop, (P.L u).re ≤ L.scale u)
    (hx : 8 ≤ (P.L z).re) (hZ : (Complex.exp (P.f z)).re ≤ 2 * (P.L z).re)
    (hy : 100*(A.C+1) ≤ y) (hd : 16*d ≤ y * (P.L z).re)
    (hl : ∀ w ∈ P.W, w.re = P.b → (P.L w).re ≤ (P.L z).re/8)
    (he : ∀ i w, w ∈ P.W → w ∈ A.E.support i → (P.L z).re/8 ≤ (P.L w).re →
      y * (P.L w).re ≤ A.E.cost i w) :
    Nonempty (L.Direct z d A.budget) := by
  have hp : 0 < (P.L z).re := by linarith
  have hC := A.C_nonneg
  have hy' : 0 ≤ y := by linarith
  have hh : 16 * max d 0 ≤ y * (P.L z).re := by
    rcases le_total 0 d with h | h
    · rwa [max_eq_left h]
    rw [max_eq_right h,mul_zero]; positivity
  have h₁ : 2 * A.charge z d ≤ y * (P.L z).re := by
    unfold charge
    nlinarith [mul_le_mul_of_nonneg_left hZ hC,mul_le_mul_of_nonneg_right hy hp.le]
  refine A.direct hz hb rfl (hr.mono fun u hu => ⟨rfl,hu⟩)
    (by linarith [P.δ_small]) hl ?_ ?_
  · intro i w hw hi hs
    have h₂ : 0 ≤ (P.L w).re := by linarith
    linarith only [mul_le_mul_of_nonneg_right h₁ h₂,
      mul_le_mul_of_nonneg_left (he i w hw hi hs) hp.le]
  change A.budget ≤ Real.exp A.budget
  linarith [Real.add_one_le_exp A.budget]

end Hilbert16.CauchyGreen.Band.Bounds

namespace Hilbert16.Flags.Layout

open Filter Set Topology Defects

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {i j : Fin (n+1)}
  {M K A B C U ε J T X W c ρ R q Y : ℝ} {N : ℕ} {z : ℂ}

/-- The characteristic side size shared by the two kinds of targets. -/
def collarSize (L : Layout f l n) (a : α) (b : Fin (n+1) → ℂ → ℂ) (i : Fin (n+1)) (u : ℝ) :=
  (1/64:ℝ) * Real.exp (L.realPath a b (prev i) u) * L.speedAt a b i u / L.rate a b i u

namespace Along

variable (D : L.Along a b M A B C U ε N i T) {u : ℝ}
include D

lemma speed_fast (hu : -B ≤ u) : 1 ≤ L.speedAt a b i u := by
  have h := D.track.g.fast hu
  rwa [D.track.speed hu] at h

lemma side_size (hu : -B ≤ u) :
    L.junctionWeight a b (prev i) u / 128 ≤ L.collarSize a b i u ∧
      L.collarSize a b i u ≤ (1/64:ℝ)*Real.exp (L.realPath a b (prev i) u) := by
  have hμ : 1 ≤ L.rate a b (prev i) u := (D.track.log _).fast hu
  have hp := D.speed_fast hu
  have hm : 0 < L.rate a b (prev i) u := zero_lt_one.trans_le hμ
  have hi : 0 < L.rate a b i u := (D.track.log _).speed_pos hu
  have he := Real.exp_pos (L.realPath a b (prev i) u)
  have h : L.rate a b i u ≤ 2 * L.rate a b (prev i) u * L.speedAt a b i u := by
    have hh : L.speedAt a b i u + L.rate a b (prev i) u = L.rate a b i u := sub_add_cancel _ _
    linarith [le_mul_of_one_le_right hm.le hp, le_mul_of_one_le_left (zero_le_one.trans hp) hμ]
  constructor
  · unfold junctionWeight collarSize
    field_simp
    linarith
  unfold collarSize
  rw [div_le_iff₀ hi]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ hm.le) (by positivity)

lemma collar_grows : Tendsto (L.collarSize a b i) atTop atTop :=
  tendsto_atTop_mono' _ ((eventually_ge_atTop (-B)).mono fun _ h => (D.side_size h).1)
    ((D.junction_grows (prev i)).atTop_div_const (by norm_num))

lemma collar_weight (hu : -B ≤ u) :
    L.targetWeight a b i u * L.collarSize a b i u = L.junctionWeight a b i u / 64 := by
  have hp : 0 < L.speedAt a b i u := zero_lt_one.trans_le (D.speed_fast hu)
  unfold targetWeight collarSize junctionWeight gapAt
  rw [Real.exp_sub]
  field_simp

lemma side_bounded {p d : ℝ} (hp : p ∈ Icc 2 U) (hz : L.FirstSector a b B C (prev i) z)
    (hd : z.re ≤ d) : (L.sideFn a b (prev i) A p z).re ≤ 2*Real.exp (L.realPath a b (prev i) d) := by
  have hs := D.strip _ z hz
  have hm := (D.track.log (prev i)).mono D.track.convex hz.1 (hz.1.trans hd) hd
  exact (((hs.upper p hp).trans hs.amplitude.2).trans
    (mul_le_of_le_one_right (by positivity) (Real.cos_le_one _))).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hm) two_pos.le)

end Along
end Hilbert16.Flags.Layout


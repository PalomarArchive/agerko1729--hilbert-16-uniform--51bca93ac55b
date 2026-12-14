module

public import Hilbert16.Flags.Phase

@[expose] public section

/-!
# Ordering of the real parts of the scales

Inside the good contour the rate gap times the smaller scale
is negligible. Nesting gives the same estimate between any two
smaller scales throughout the first sector of the top scale.
-/

open Filter Asymptotics Function Set
open scoped Topology

noncomputable section

namespace Hilbert16.Flags

theorem PhaseComparison.ratio {θ φ D d ε : ℝ} (h : PhaseComparison θ φ D d)
    (he : 0 < ε) (hd : 0 < D) (hh : d ≤ D) (ht : ε ≤ D*Real.cos θ) :
    Real.cos φ ≤ 8*(1 + (D-d)/ε)*Real.cos θ := by
  have hi : D-d ≤ (D-d)/ε*(D*Real.cos θ) := by
    calc
      D-d = (D-d)/ε * ε := (div_mul_cancel₀ _ he.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left ht (by positivity)
  apply le_of_mul_le_mul_left _ hd
  nlinarith only [hi, h.upper]

namespace Layout.Ray

variable {α β : Type*} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {g : Filter β} {i j k : Fin (n+1)} {w : β → ℝ} {ε : ℝ} (R : L.Ray g)

def cZ (i : Fin (n+1)) : VPath β := fun a v => Complex.exp (R.P i a v)

def realZ (i : Fin (n+1)) (p : β × ℝ) := (sample (R.cZ i) p).re

def V (i : Fin (n+1)) (a : β) := R.Z i a / R.D i a

def inside (w : β → ℝ) (i : Fin (n+1)) (ε : ℝ) :=
  R.sector w i ⊓ 𝓟 {p | ε ≤ R.D i p.1 * Real.cos (R.angle i p)}

def contour (w : β → ℝ) (i : Fin (n+1)) (ε : ℝ) :=
  R.sector w i ⊓ 𝓟 {p | R.D i p.1 * Real.cos (R.angle i p) = ε}

theorem contour_le_inside : R.contour w i ε ≤ R.inside w i ε :=
  inf_le_inf_left _ (principal_mono.mpr fun _ h => h.ge)

theorem in_inside : ∀ᶠ p in R.inside w i ε, ε ≤ R.D i p.1 * Real.cos (R.angle i p) :=
  eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)

theorem on_contour : ∀ᶠ p in R.contour w i ε, R.D i p.1 * Real.cos (R.angle i p) = ε :=
  eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)

theorem Z_pos (i : Fin (n+1)) (a : β) : 0 < R.Z i a := Real.exp_pos _

theorem realZ_eq (i : Fin (n+1)) (p : β × ℝ) :
    R.realZ i p = ‖sample (R.cZ i) p‖ * Real.cos (R.angle i p) := by
  simp only [realZ, cZ, sample, Complex.norm_exp, Complex.exp_re, angle]

theorem sector_fst : Tendsto Prod.fst (R.sector w i) g := slab_fst.mono_left inf_le_left

theorem inside_fst : Tendsto Prod.fst (R.inside w i ε) g := R.sector_fst.mono_left inf_le_left

theorem cos_nonneg : ∀ᶠ p in R.sector w i, 0 ≤ Real.cos (R.angle i p) :=
  R.in_sector.mono fun _ hp => Real.cos_nonneg_of_mem_Icc (abs_le.mp hp)

theorem realZ_nonneg : ∀ᶠ p in R.sector w i, 0 ≤ R.realZ i p := by
  filter_upwards [R.cos_nonneg] with p hp
  rw [R.realZ_eq]
  positivity

variable {R}
namespace Smooth

variable [l.NeBot] (h : R.Smooth)
include h

theorem sector_le_inside (hj : j < i) (hw : Width g w (R.D i)) (hb : R.Controlled w i)
    (ε : ℝ) : R.sector w i ≤ R.inside w j ε :=
  le_inf (h.sector_le hj hw hb) (le_principal_iff.mpr ((h.nesting hj hw hb).eventually_ge_atTop ε))

theorem amplitude (hw : Width g w (R.D i)) (hb : R.Controlled w i) :
    ∀ᶠ p in slab g w, R.Z i p.1 / 2 ≤ ‖sample (R.cZ i) p‖ ∧
      ‖sample (R.cZ i) p‖ ≤ 2 * R.Z i p.1 := by
  have hr := (h.angular _ hw hb).value.exp_norm_ratio hw
  filter_upwards [hr.eventually (Icc_mem_nhds (by norm_num : (1:ℝ)/2 < 1) one_lt_two)]
    with p hp
  change 1/2 ≤ ‖sample (R.cZ i) p‖ / R.Z i p.1 ∧ _ at hp
  exact ⟨by linarith only [(le_div_iff₀ (R.Z_pos _ _)).mp hp.1],
    (div_le_iff₀ (R.Z_pos _ _)).mp hp.2⟩

theorem realZ_bounds (hw : Width g w (R.D i)) (hb : R.Controlled w i) :
    ∀ᶠ p in R.sector w i, R.Z i p.1 / 2 * Real.cos (R.angle i p) ≤ R.realZ i p ∧
      R.realZ i p ≤ 2 * R.Z i p.1 * Real.cos (R.angle i p) := by
  filter_upwards [(h.amplitude hw hb).filter_mono inf_le_left, R.cos_nonneg] with p hp hc
  rw [R.realZ_eq]
  exact ⟨mul_le_mul_of_nonneg_right hp.1 hc, mul_le_mul_of_nonneg_right hp.2 hc⟩

theorem inside_lower (hw : Width g w (R.D i)) (hb : R.Controlled w i) :
    ∀ᶠ p in R.inside w i ε, ε/2 * R.V i p.1 ≤ R.realZ i p := by
  filter_upwards [R.in_inside, (h.realZ_bounds hw hb).filter_mono inf_le_left,
    R.inside_fst.eventually ((h.D_grows i).eventually_gt_atTop 0)] with p hp hc hd
  refine le_trans ?_ hc.1
  have hh := mul_le_mul_of_nonneg_left hp (R.Z_pos i p.1).le
  unfold V
  field_simp
  nlinarith only [hh]

theorem V_grows (i : Fin (n+1)) : Tendsto (R.V i) g atTop := by
  refine tendsto_atTop.mpr fun C => ?_
  have he := ((h.rates i).logRate.rate_lt_exp.const_mul_left C).bound one_pos
  filter_upwards [he, (h.D_grows i).eventually_gt_atTop 0] with a he hd
  apply (le_div_iff₀ hd).mpr
  change ‖C * R.D i a‖ ≤ 1 * ‖R.Z i a‖ at he
  rw [one_mul, Real.norm_of_nonneg (R.Z_pos _ _).le] at he
  exact (le_abs_self _).trans he

theorem gap_scale_small (hj : j < i) (ε : ℝ) :
    (fun a => (1 + (R.D i a-R.D j a)/ε)*R.Z j a) =o[g] R.Z i := by
  have he := ((h.rates i).gaps _ hj).rate_lt_exp
  have hh : (fun a => (R.D i a - R.D j a)*R.Z j a) =o[g] R.Z i := by
    refine (he.mul_isBigO (isBigO_refl (R.Z j) g)).congr_right fun a => ?_
    simp only [Z, comp_apply, Pi.sub_apply, ← Real.exp_add, sub_add_cancel]
  refine ((R.Z_separated hj).add (hh.const_mul_left ε⁻¹)).congr_left fun a => ?_
  ring

theorem inside_order (hj : j < i) (he : 0 < ε) (hw : Width g w (R.D i)) (hb : R.Controlled w i) :
    R.realZ j =o[R.inside w i ε] R.realZ i := by
  have hm : R.inside w i ε ≤ R.sector w j := inf_le_left.trans (h.sector_le hj hw hb)
  have hi := h.realZ_bounds hw hb
  have hj' := h.realZ_bounds (hw.mono (h.D_bigO hj.le)) (hb.mono hj.le)
  refine isLittleO_iff.mpr fun c hc => ?_
  have hx := (h.gap_scale_small hj ε).bound (by positivity : 0 < c/32)
  filter_upwards [hi.filter_mono inf_le_left, hj'.filter_mono hm, R.in_inside,
    R.cos_nonneg.filter_mono inf_le_left, R.realZ_nonneg.filter_mono hm,
    (h.relative_phase hj hw hb).filter_mono inf_le_left, R.inside_fst.eventually hx,
    R.inside_fst.eventually ((h.D_grows i).eventually_gt_atTop 0),
    R.inside_fst.eventually ((h.D_gap_grows hj).eventually_ge_atTop 0)]
    with p hi hj hp ht hj0 hcomp hsmall hd hgap
  have hjp := R.Z_pos j p.1
  have hip := R.Z_pos i p.1
  change 0 ≤ R.D i p.1 - R.D j p.1 at hgap
  have hc' := hcomp.ratio he hd (sub_nonneg.mp hgap) hp
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hip.le] at hsmall
  have hip' : 0 ≤ R.realZ i p := (mul_nonneg (half_pos hip).le ht).trans hi.1
  rw [Real.norm_of_nonneg hj0, Real.norm_of_nonneg hip']
  nlinarith only [mul_le_mul_of_nonneg_left hc' hjp.le,
    mul_le_mul_of_nonneg_right hsmall ht, hj.2, mul_le_mul_of_nonneg_left hi.1 hc.le]

/-- Proposition 4.23(iii), throughout the full first sector. -/
theorem later_order (hj : j < i) (hk : k < j) (hw : Width g w (R.D i)) (hb : R.Controlled w i) :
    R.realZ k =o[R.sector w i] R.realZ j :=
  (h.inside_order hk one_pos (hw.mono (h.D_bigO hj.le)) (hb.mono hj.le)).mono
    (h.sector_le_inside hj hw hb 1)

/-- Polynomial buffer for every smaller scale, also at the right angle. -/
theorem later_buffer (hj : j < i) (hw : Width g w (R.D i)) (hb : R.Controlled w i) :
    ∀ᶠ p in R.sector w i, R.Z j p.1 / R.F j p.1 ^ 2 ≤ R.realZ j p := by
  have hh := (h.inside_lower (hw.mono (h.D_bigO hj.le)) (hb.mono hj.le)).filter_mono
    (h.sector_le_inside hj hw hb 2)
  filter_upwards [hh, R.sector_fst.eventually ((h.D_grows j).eventually_gt_atTop 0),
    R.sector_fst.eventually ((h.rates j).logRate.upper.bound one_pos)] with p hp hd he
  rw [div_self two_ne_zero, one_mul] at hp
  rw [Real.norm_of_nonneg hd.le, one_mul, Real.norm_of_nonneg (sq_nonneg _)] at he
  exact (div_le_div_of_nonneg_left (R.Z_pos _ _).le hd he).trans hp

/-- Proposition 4.23(v). -/
theorem contour_ratio (hw : Width g w (R.D i)) (hb : R.Controlled w i) :
    Tendsto (fun p => R.realZ i p / R.V i p.1) (R.contour w i ε) (𝓝 ε) := by
  have hm : R.contour w i ε ≤ slab g w := inf_le_left.trans inf_le_left
  have hr := (((h.angular _ hw hb).value.exp_norm_ratio hw).mono_left hm).mul_const ε
  rw [one_mul] at hr
  refine hr.congr' ?_
  filter_upwards [R.on_contour] with p hp
  rw [R.realZ_eq, ← hp, V]
  change ‖sample (R.cZ i) p‖ / R.Z i p.1 * _ = _
  rw [div_div_eq_mul_div]
  ring

theorem contour_order (hj : j < i) (he : 0 < ε) (hw : Width g w (R.D i)) (hb : R.Controlled w i) :
    R.realZ j =o[R.contour w i ε] (R.V i ∘ Prod.fst) := by
  have hm : R.contour w i ε ≤ R.sector w i := inf_le_left
  refine ((h.inside_order hj he hw hb).mono R.contour_le_inside).trans_isBigO
    (IsBigO.of_bound (2*ε) ?_)
  filter_upwards [(h.realZ_bounds hw hb).filter_mono hm, R.on_contour,
    R.realZ_nonneg.filter_mono hm, (R.sector_fst.mono_left hm).eventually
    ((h.D_grows i).eventually_gt_atTop 0)] with p hp he hn hd
  rw [comp_apply, Real.norm_of_nonneg hn, V, Real.norm_of_nonneg (div_pos (R.Z_pos _ _) hd).le]
  refine hp.2.trans_eq ?_
  rw [← he]
  field_simp

end Smooth
end Layout.Ray
end Hilbert16.Flags

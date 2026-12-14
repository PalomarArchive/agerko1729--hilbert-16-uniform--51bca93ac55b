module

public import Hilbert16.Transfer.Sector.Resonance

@[expose] public section

/-! At small radii move to the outer end of the plateau
along a radial segment. Resonance costs only a polynomial
factor in the positive degree. -/

noncomputable section
namespace Hilbert16.Transfer.Sector
open Set Filter Topology Metric
variable {f g : ℂ → ℂ} {z w v : ℂ} {Ω : Set ℂ} {M a b t x : ℝ}
variable {P : Plane} {D : Profile} {F G : Kernel} {k C r s u : ℝ}

variable {δ : ℝ}

def Profile.factor (D : Profile) (k δ : ℝ) :=
  Real.exp 2*(margin δ + 2*k*(D.high+2))

namespace Valid
variable (h : Valid P D k C F M) (hs : Spacing δ D.exp) (hk : 48*C ≤ k) (hf : D.fast=0)
include h hs hk hf

omit hk hf in
lemma margin_le : margin δ ≤ D.factor k δ := by
  have hp := margin_pos hs.pos
  have := D.hpos
  have := h.shift
  exact (le_add_of_nonneg_right (by positivity)).trans
    (le_mul_of_one_le_left (by positivity) (Real.one_le_exp (by norm_num)))

lemma int_bound (hz : z ∈ P.region) :
    ‖(F.int D.exp).funOf z‖ ≤ M*D.factor k δ * D.weight k (P.R z) ∧
    ‖F.res D.exp‖ ≤ M*Real.exp 2 * D.weight k (P.R z) := by
  have hw := D.weight_pos k (P.R z)
  have hm := margin_pos hs.pos
  have hM := h.nonneg
  by_cases hi : k*(D.high+1) < P.R z
  · have hu : z ∈ (D.far P k).region := (P.raised _).mpr ⟨hz,hi⟩
    exact ⟨(h.int_large hs hk hf hu).trans (by gcongr; exact h.margin_le hs),
      (h.res_large hk hf hu).trans (by gcongr; exact le_mul_of_one_le_right hM (Real.one_le_exp (by norm_num)))⟩
  have hr := zero_lt_one.trans_le (P.big hz)
  have hp := zero_lt_one.trans_le h.shift
  have hd := D.hpos
  let A := M * Real.exp 2 * D.weight k (P.R z)
  let u := k*(D.high+2)/P.R z
  have hu : 1 ≤ u := by unfold u; rw [le_div_iff₀ hr]; linarith
  have hu' : u ≤ k*(D.high+2) := div_le_self (by positivity) (P.big hz)
  have hA : 0 ≤ A := by unfold A; positivity
  let w (t : ℝ) := z*t
  have hR : P.R (w u)=k*(D.high+2) := by rw [P.R_scale,mul_div_cancel₀ _ hr.ne']
  have hi' : w u ∈ (D.far P k).region := (P.raised _).mpr ⟨P.scale hz hu,by rw [hR]; linarith⟩
  have hB (t : ℝ) (ht : t ∈ Icc 1 u) : M*D.weight k (P.R (w t)) ≤ A := by
    have hv : P.R z ≤ P.R (w t) := by rw [P.R_scale]; exact le_mul_of_one_le_right hr.le ht.1
    have hu : P.R (w t) ≤ k*(D.high+2) := by rw [← hR,P.R_scale,P.R_scale]; exact mul_le_mul_of_nonneg_left ht.2 hr.le
    exact (mul_le_mul_of_nonneg_left (D.plateau hf hp hr hv hu) hM).trans_eq (by unfold A; ring)
  have hv := hB u ⟨hu,le_rfl⟩
  have hres := (h.res_large hk hf hi').trans hv
  let g := (F.int D.exp).funOf ∘ w
  let v := fun t : ℝ => (F.funOf (w t)-F.res D.exp)/(t:ℂ)
  have hb (t) (ht : t ∈ Icc 1 u) : ‖v t‖ ≤ 2*A := by
    unfold v; rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (zero_le_one.trans ht.1)]
    refine (div_le_self (norm_nonneg _) ht.1).trans ((norm_sub_le _ _).trans ?_)
    exact (add_le_add ((h.bound _ (P.scale hz ht.1)).trans (hB _ ht)) hres).trans_eq (by ring)
  have hd (t) (ht : t ∈ Icc 1 u) : HasDerivWithinAt g (v t) (Icc 1 u) t := by
    have hn := P.nz hz
    have hd := (h.int_deriv (P.scale hz ht.1)).comp t ((ODE.ofReal_deriv t).const_mul z)
    apply HasDerivAt.hasDerivWithinAt
    refine hd.congr_deriv ?_
    unfold v w
    rw [mul_one,mul_comm z (t:ℂ),← div_div,div_mul_cancel₀ _ hn]
  have hh := (convex_Icc (1:ℝ) u).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (show u ∈ Icc 1 u from ⟨hu,le_rfl⟩) (show (1:ℝ) ∈ Icc 1 u from ⟨le_rfl,hu⟩)
  rw [Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hu)] at hh
  have ha : ‖g u‖ ≤ margin δ*A := by
    refine (h.int_large hs hk hf hi').trans ?_
    rw [mul_comm M (margin δ),mul_assoc]
    exact mul_le_mul_of_nonneg_left hv hm.le
  refine ⟨?_,hres⟩
  rw [show (F.int D.exp).funOf z = g 1 - g u + g u by simp [g,w]]
  refine (norm_add_le _ _).trans ((add_le_add hh ha).trans ?_)
  rw [show M*D.factor k δ*D.weight k (P.R z)=2*A*(k*(D.high+2)) + margin δ*A by unfold Profile.factor A; ring]
  gcongr; linarith

theorem integrate : Valid P D k C (F.int D.exp) (M*D.factor k δ) := by
  have ht := h.margin_le hs
  have hm := h.nonneg
  have hp := (margin_pos hs.pos).trans_le ht
  refine ⟨by positivity,h.size,h.shift,?_,fun _ hz => (h.int_bound hs hk hf hz).1,?_,?_⟩
  · exact (show DifferentiableOn ℂ _ _ from fun _ hz =>
      (h.int_deriv hz).differentiableAt.differentiableWithinAt).analyticOnNhd P.isOpen
  · intro i
    refine (h.coeff_int hs i).trans ?_
    have hh := D.budget_nonneg h.pos i
    rw [div_eq_mul_one_div M]
    gcongr
    exact (div_le_div_of_nonneg_right (by norm_num) hs.pos.le).trans ((le_max_left _ _).trans ht)
  intro j z hz
  refine (h.int_error hs hk hf hz j).trans ?_
  have hh := D.cost_nonneg h.pos (zero_le_one.trans (P.big (D.near hz))) k j
  gcongr

end Valid
end Hilbert16.Transfer.Sector


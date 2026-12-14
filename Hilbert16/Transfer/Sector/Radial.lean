module

public import Hilbert16.Transfer.Sector.Kernel

@[expose] public section

/-! Primitives on radial rays, expressed in logarithmic
coordinates. -/

noncomputable section
namespace Hilbert16.Transfer.Sector
open Set Filter Topology Metric
variable {f g : ℂ → ℂ} {z w v : ℂ} {Ω : Set ℂ} {M a b t x : ℝ}
variable {P : Plane} {D : Profile} {F G : Kernel} {k C r s u : ℝ}


def lift (f : ℂ → ℂ) := f ∘ Complex.exp
def Plane.cover (P : Plane) := Complex.exp ⁻¹' P.region
def Plane.last (P : Plane) (z : ℂ) := P.R (Complex.exp z)
def primitive (f : ℂ → ℂ) := tail 1 (lift f) ∘ Complex.log

@[simp] lemma exp_path (z : ℂ) (t : ℝ) : Complex.exp (path z 1 t) = Complex.exp z*Real.exp t := by
  simp [path,Complex.exp_add,Complex.ofReal_exp]

lemma Plane.log_in (P : Plane) (hz : z ∈ P.region) : Complex.log z ∈ P.cover := by
  change Complex.exp (Complex.log z) ∈ P.region
  rwa [Complex.exp_log (P.nz hz)]

lemma Profile.radial (D : Profile) (hr : 0 < r) (hs : 1 ≤ s) (k : ℝ) :
    D.weight k (r*s) ≤ D.weight k r*Real.exp (D.exp*Real.log s) := by
  have hp := zero_lt_one.trans_le hs
  have hv := D.shift_pos k hr
  have hd : D.shift k (r*s) ≤ D.shift k r*s := by
    exact max_le (mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le)
      ((le_max_right _ _).trans (le_mul_of_one_le_right hv.le hs))
  have he : Real.log (4*D.shift k (r*s)) ≤ Real.log (4*D.shift k r) + Real.log s := by
    rw [← Real.log_mul (by positivity) hp.ne',mul_assoc]
    have := D.shift_pos k (mul_pos hr hp)
    exact Real.log_le_log (by positivity) (by gcongr)
  have hh : Real.log (2/(r*s)) = Real.log (2/r)-Real.log s := by
    rw [← div_div,Real.log_div (by positivity) hp.ne']
  have hf : Real.log (4*(r*s)) = Real.log (4*r)+Real.log s := by
    rw [← mul_assoc,Real.log_mul (by positivity) hp.ne']
  rw [weight,weight,← Real.exp_add,Real.exp_le_exp]
  unfold heat exp
  rw [hh,hf]
  linarith only [mul_le_mul_of_nonneg_left he D.hpos]

namespace Profile
variable (D)

def ray (k : ℝ) (j : ℕ) (r : ℝ) := D.weight k r*(2/r)^j

lemma ray_pos (k : ℝ) (j : ℕ) (hr : 0 < r) : 0 < D.ray k j r := by
  unfold ray; have := D.weight_pos k r; positivity

lemma cost_ray (k C r : ℝ) (j : ℕ) : D.cost k C j r = D.budget C j * D.ray k j r := by
  unfold cost ray; ring

lemma scaled (hr : 0 < r) (ht : 0 ≤ t) (k : ℝ) (j : ℕ) :
    D.ray k j (r * Real.exp t) ≤ D.ray k j r * Real.exp (-(j-D.exp)*t) := by
  have h := D.radial hr (Real.one_le_exp ht) k
  rw [Real.log_exp] at h
  unfold ray
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq ?_
  rw [← div_div,div_eq_mul_inv _ (Real.exp t),mul_pow,← Real.exp_neg,← Real.exp_nat_mul,mul_mul_mul_comm,
    ← Real.exp_add]
  congr 2
  ring

end Profile

structure Light (P : Plane) (D : Profile) (k : ℝ) (f : ℂ → ℂ) (j : ℕ) (M : ℝ) : Prop where
  pos : D.exp < j
  nonneg : 0 ≤ M
  hol : AnalyticOnNhd ℂ f P.region
  bound : ∀ z ∈ P.region, ‖f z‖ ≤ M * D.ray k j (P.R z)

namespace Light
variable {j i : ℕ} (h : Light P D k f j M)
include h

lemma decay : Decay P.cover 1 (lift f) (fun z => M*D.ray k j (P.last z)) (j-D.exp) := by
  have hh : ∀ z ∈ P.cover, ∀ t ≥ (0:ℝ), path z 1 t ∈ P.cover := by
    intro z hz t ht
    change Complex.exp (path z 1 t) ∈ P.region
    rw [exp_path]
    exact P.scale hz (Real.one_le_exp ht)
  refine ⟨P.isOpen.preimage Complex.continuous_exp,hh,fun _ hz => (h.hol _ hz).comp analyticAt_cexp,
    sub_pos.mpr h.pos,?_,?_⟩
  · intro z hz
    have hu : Continuous P.last := P.continuousR.comp Complex.continuous_exp
    have hr : 0 < P.last z := zero_lt_one.trans_le (P.big hz)
    have hv := (D.weight_cont k hr).comp hu.continuousAt
    exact (continuousAt_const.mul (hv.mul ((continuousAt_const.div hu.continuousAt hr.ne').pow _))).continuousWithinAt
  intro z hz t ht
  refine (h.bound _ (hh _ hz _ ht)).trans ?_
  rw [exp_path,P.R_scale,mul_assoc]
  exact mul_le_mul_of_nonneg_left (D.scaled (zero_lt_one.trans_le (P.big hz)) ht _ _) h.nonneg

lemma derivative (hz : z ∈ P.region) : HasDerivAt (primitive f) (f z / z) z := by
  refine ((h.decay.derivative (P.log_in hz)).comp z (Complex.hasDerivAt_log (P.slit hz))).congr_deriv ?_
  simp only [lift,Function.comp_apply,Complex.exp_log (P.nz hz),div_eq_mul_inv]

lemma size (hz : z ∈ P.region) :
    ‖primitive f z‖ ≤ (M*D.ray k j (P.R z))*(1-Real.exp (-(j-D.exp)))⁻¹ := by
  simpa only [primitive,Function.comp_apply,norm_one,one_mul,Plane.last,Complex.exp_log (P.nz hz)] using
    h.decay.size (P.log_in hz)

theorem exact (hg : Light P D k g i a) (hd : ∀ z ∈ P.region, HasDerivAt g (f z / z) z)
    (hz : z ∈ P.region) : primitive f z = g z := by
  have hi (w) (hw : w ∈ P.cover) : HasDerivAt (lift g) (lift f w) w := by
    refine ((hd _ hw).comp w (Complex.hasDerivAt_exp w)).congr_deriv ?_
    exact div_mul_cancel₀ _ (Complex.exp_ne_zero _)
  have he := h.decay.value hg.decay (P.log_in hz) hi
  simpa only [primitive,lift,Function.comp_apply,Complex.exp_log (P.nz hz)] using he

theorem subtract (hg : Light P D k g i a) (hz : z ∈ P.region) :
    primitive (f-g) z = primitive f z - primitive g z :=
  h.decay.subtract hg.decay (P.log_in hz)

end Light
end Hilbert16.Transfer.Sector


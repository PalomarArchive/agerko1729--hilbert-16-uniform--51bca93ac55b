module

public import Hilbert16.Transfer.Clusters.Rates

@[expose] public section

/-! An open angular domain about comparable complex clocks. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type*}
namespace Rates
variable {A : ℝ} (R : Rates A)

def Zone (c z : ℂ) := 0 < z.re ∧ R.K*‖c‖ < 1/4 ∧ R.K*|(c*z).re| < z.re/4 ∧ ‖z‖ < Real.exp (z.re*A/16)

lemma open_zone : IsOpen {w : ℂ × ℂ | R.Zone w.1 w.2} := by
  have he : Continuous (fun w : ℂ × ℂ => w.2.re) := Complex.continuous_re.comp continuous_snd
  exact (isOpen_lt continuous_const he).inter ((isOpen_lt (continuous_const.mul continuous_fst.norm) continuous_const).inter
    ((isOpen_lt (continuous_const.mul (Complex.continuous_re.comp (continuous_fst.mul continuous_snd)).abs) (he.div_const _)).inter
    (isOpen_lt continuous_snd.norm (Real.continuous_exp.comp ((he.mul continuous_const).div_const _)))))

lemma error (ha : a ∈ R.S) (hc : R.K*‖c‖ ≤ 1/4) : ‖value a c-a.1‖ ≤ a.1/4 := by
  rw [value,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  nlinarith only [mul_le_mul_of_nonneg_right (R.curve _ ha) (norm_nonneg c),
    mul_le_mul_of_nonneg_right hc (R.nonneg ha)]

lemma limits (ha : a ∈ R.S) (hc : R.K*‖c‖ ≤ 1/4) :
    3*a.1/4 ≤ height c a ∧ ‖value a c‖ ≤ 5*a.1/4 := by
  have h := R.error ha hc
  have h' := (Complex.abs_re_le_norm (value a c-a.1)).trans h
  rw [Complex.sub_re,Complex.ofReal_re,abs_le] at h'
  have hn := norm_sub_norm_le (value a c) (a.1:ℂ)
  rw [Complex.norm_real,Real.norm_of_nonneg (R.nonneg ha)] at hn
  change 3*a.1/4 ≤ (value a c).re ∧ _
  exact ⟨by linarith [h'.1],by linarith⟩

variable {R} (hv : R.Zone c z)
include hv

lemma Zone.lower (ha : a ∈ R.S) : a.1*z.re/2 ≤ total a c z := by
  have hu : |a.2*(c*z).re| ≤ a.1*(z.re/4) := by
    rw [abs_mul]
    have ht := mul_le_mul_of_nonneg_right (R.curve _ ha) (abs_nonneg (c*z).re)
    nlinarith only [ht,mul_le_mul_of_nonneg_right hv.2.2.1.le (R.nonneg ha)]
  rw [total,value,add_mul,mul_assoc,Complex.add_re,Complex.mul_re,Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  linarith [(abs_le.mp hu).1,mul_nonneg (R.nonneg ha) hv.1.le]

lemma Zone.angle (ha : a ∈ R.S) : z.re/4*‖value a c‖ ≤ total a c z := by
  have hm := (R.limits ha hv.2.1.le).2
  linarith [hv.lower ha,mul_le_mul_of_nonneg_left hm hv.1.le,mul_nonneg (R.nonneg ha) hv.1.le]

lemma Zone.size : ‖z‖ ≤ margin A*Real.exp (z.re/4*A/4) := by
  rw [show z.re/4*A/4=z.re*A/16 by ring]
  exact hv.2.2.2.le.trans (le_mul_of_one_le_left (Real.exp_pos _).le (margin_ge A))

lemma Zone.first (ha : a ∈ R.S) : height 0 a / 2 ≤ height c a := by
  have ht := (R.limits ha hv.2.1.le).1
  change (value a 0).re/2 ≤ _
  simp only [value,mul_zero,add_zero,Complex.ofReal_re]
  linarith [R.nonneg ha]

theorem Zone.cone (h : R.Legal l) : Cone c z A (z.re/4) l := by
  refine ⟨R.pos,by linarith [hv.1],hv.size,fun a ha => hv.angle (h.mem _ ha),?_⟩
  intro a k hk
  obtain ⟨u,hu,he⟩ := h.spread _ _ hk
  have ht := (R.limits (h.mem _ (hk.subset hu)) hv.2.1.le).1
  change _ ≤ (value u c).re at ht
  exact ⟨u,hu,by linarith [R.nonneg (h.mem _ (hk.subset hu)),(le_abs_self _).trans (Complex.abs_re_le_norm (value u c))]⟩

theorem Zone.axis {L : Letters I} (h : L.Generators R.S) (hp : L.Positive (height 0) (2*A)) :
    L.Axis c z A (z.re/4) := by
  refine ⟨R.pos,by linarith [hv.1],hv.size,⟨hv.angle h.damp,fun i => hv.angle (h.left i),fun i => hv.angle (h.right i)⟩,
    ⟨by linarith [hv.first h.damp,hp.damp],fun i => by linarith [hv.first (h.left i),hp.left i],
    fun i => by linarith [hv.first (h.right i),hp.right i],?_⟩⟩
  intro i
  linarith [hv.first (h.left i),hv.first (h.right i),hp.fast i]

end Rates
end Hilbert16.Transfer.Cluster


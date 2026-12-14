module

public import Hilbert16.Transfer.Slopes.Spin

@[expose] public section

/-! Limits of bounded units with a small imaginary part on
possibly very narrow annular sectors. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster
open Set Filter Topology
variable {α : Type*} {l : Filter α} {b : α → ℝ} {u v : α → ℂ} {r s : ℝ}

structure PhaseLimit (l : Filter α) (b : α → ℝ) (u : α → ℂ) (r : ℝ) : Prop where
  value : Tendsto u l (𝓝 (r:ℂ))
  error : Tendsto (fun x => (u x).im/b x) l (𝓝 0)

namespace PhaseLimit

lemma const (r : ℝ) : PhaseLimit l b (fun _ => (r:ℂ)) r := by
  refine ⟨tendsto_const_nhds,?_⟩
  simp only [Complex.ofReal_im,zero_div]
  exact tendsto_const_nhds

lemma of_bound (hv : Tendsto u l (𝓝 (r:ℂ))) (hb : ∀ᶠ x in l, 0 < b x)
    (hi : ∀ ε > (0:ℝ), ∀ᶠ x in l, |(u x).im| ≤ ε*b x) : PhaseLimit l b u r := by
  refine ⟨hv,Metric.tendsto_nhds.mpr (fun ε he => ?_)⟩
  filter_upwards [hb,hi _ (half_pos he)] with x hb hi
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hb]
  exact ((div_le_iff₀ hb).mpr hi).trans_lt (half_lt_self he)

variable (h : PhaseLimit l b u r)
include h

lemma real : Tendsto (fun x => (u x).re) l (𝓝 r) := Complex.continuous_re.continuousAt.tendsto.comp h.value

lemma mono {m : Filter α} (hm : m ≤ l) : PhaseLimit m b u r :=
  ⟨h.value.mono_left hm,h.error.mono_left hm⟩

lemma congr (hv : u =ᶠ[l] v) : PhaseLimit l b v r :=
  ⟨h.value.congr' hv,h.error.congr' (hv.mono fun _ hx => by rw [hx])⟩

lemma add (k : PhaseLimit l b v s) : PhaseLimit l b (u+v) (r+s) := by
  constructor
  · rw [Complex.ofReal_add]; exact h.value.add k.value
  simpa only [Pi.add_apply,Complex.add_im,add_div,zero_add] using h.error.add k.error

lemma mul (k : PhaseLimit l b v s) : PhaseLimit l b (u*v) (r*s) := by
  constructor
  · rw [Complex.ofReal_mul]; exact h.value.mul k.value
  have he := (h.real.mul k.error).add (k.real.mul h.error)
  simp only [mul_zero,zero_add] at he
  refine he.congr' (.of_forall fun x => ?_)
  simp only [Pi.mul_apply,Complex.mul_im]; ring

lemma inv (hr : r ≠ 0) : PhaseLimit l b u⁻¹ r⁻¹ := by
  constructor
  · rw [Complex.ofReal_inv]; exact h.value.inv₀ (by simp [hr])
  have he := h.error.neg.div (h.value.norm.pow 2) (by simp [hr])
  simp only [neg_zero,zero_div] at he
  refine he.congr' (.of_forall fun x => ?_)
  simp only [Pi.div_apply,Pi.inv_apply,Complex.inv_im,Complex.normSq_eq_norm_sq]; ring

lemma div (k : PhaseLimit l b v s) (hs : s ≠ 0) : PhaseLimit l b (u/v) (r/s) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact h.mul (k.inv hs)

lemma spin {B Z : α → ℂ} (hr : 0 < r) (ha : ∀ᶠ x in l,
    0 < b x ∧ b x ≤ 2 ∧ |(Z x).im| ≤ Real.pi/2 ∧ b x/2 ≤ |(Z x).im|)
    (he : ∀ᶠ x in l, |(B x).im| ≤ b x/256) :
    ∀ᶠ x in l, Residue.Grid.Spin (u x*Complex.exp (B x)) (Z x) (b x) := by
  have hv := h.error.abs.eventually_lt (h.value.norm.div_const 256)
    (by simp [Complex.norm_real,Real.norm_of_nonneg hr.le,hr])
  have ht := (h.value.norm.div_const 2).eventually_lt h.real
    (by rw [Complex.norm_real,Real.norm_of_nonneg hr.le]; linarith)
  filter_upwards [ha,he,hv,ht] with x ha he hv ht
  have hp := Real.exp_pos (B x).re
  have hs : |Real.sin (B x).im| ≤ b x/256 := Real.abs_sin_le_abs.trans he
  have hc : (1:ℝ)/2 ≤ Real.cos (B x).im := by
    have hh := (Flags.cos_right_angle (abs_nonneg (B x).im)
      (by linarith [Real.pi_gt_three,ha.2.1])).1
    rw [Real.cos_abs] at hh
    linarith [Real.pi_gt_three,ha.2.1]
  rw [abs_div,abs_of_pos ha.1,div_lt_iff₀ ha.1] at hv
  have hw : 0 < (u x).re := by linarith [norm_nonneg (u x)]
  have hn := Complex.abs_re_le_norm (u x)
  rw [abs_of_pos hw] at hn
  have hn' := hw.trans_le hn
  refine ⟨ha.1,ha.2.1,ha.2.2.1,ha.2.2.2,?_,?_⟩
  · have ht' : 0 < (u x).re*Real.cos (B x).im - (u x).im*Real.sin (B x).im := by
      have hi := (le_abs_self ((u x).im*Real.sin (B x).im)).trans_eq (abs_mul _ _)
      linarith [mul_le_mul_of_nonneg_left hc hw.le,mul_le_of_le_one_right (abs_nonneg (u x).im) (Real.abs_sin_le_one (B x).im),
        mul_le_mul_of_nonneg_left ha.2.1 hn'.le]
    simp only [Complex.mul_re,Complex.exp_re,Complex.exp_im]
    linarith only [mul_pos ht' hp]
  have ht' : |(u x).re*Real.sin (B x).im+(u x).im*Real.cos (B x).im| ≤ ‖u x‖*b x/64 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos hw]
    linarith [mul_le_mul hn hs (abs_nonneg _) hn'.le,
      mul_le_of_le_one_right (abs_nonneg (u x).im) (Real.abs_cos_le_one (B x).im),mul_pos hn' ha.1]
  have eq : (u x*Complex.exp (B x)).im =
      ((u x).re*Real.sin (B x).im+(u x).im*Real.cos (B x).im)*Real.exp (B x).re := by
    rw [Complex.mul_im,Complex.exp_re,Complex.exp_im]; ring
  rw [eq,abs_mul,abs_of_pos hp,norm_mul,Complex.norm_exp]
  linarith only [mul_le_mul_of_nonneg_right ht' hp.le]

end PhaseLimit
end Hilbert16.Transfer.Cluster


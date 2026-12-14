module

public import Hilbert16.Flags.SideGenerated

@[expose] public section

/-! On the moving side of an intermediate band the logarithms
of faster dependent scales are controlled by the same linear
forms as in the real flag. -/

noncomputable section
open Function Set Filter Topology Asymptotics
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type*} {Y : Type} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] (bg : Fin (n+1) → Y → ℂ)
  {J : Set Y} {i r : Fin (n+1)}

def sideForm (c : Fin (n+1) → ℝ) (a : Y → ℂ) : Point n Y → ℝ :=
  (∑ j, c j • height j) + fun w => (a w.2).re

lemma side_linear {c : Fin (n+1) → ℝ} {a : Y → ℂ} (h : ∀ j, c j ≠ 0 → j ≤ i) (ha : ContinuousOn a J) :
    (sideForm c a - c i • height i) =o[L.sideFilter bg J i] height i := by
  apply dominant_sum _ fun j hj hc => L.side_separated bg J i ((h j hc).lt_of_ne hj) le_rfl
  apply IsLittleO.of_bound
  intro b hb
  refine ⟨0,?_⟩
  filter_upwards [] with A β m _ B U p T ord K hi
  obtain ⟨C,hC⟩ := hi.band.compact.exists_bound_of_continuousOn (ha.mono hi.subset)
  have h := ((T.re_large i 0).mono_left (T.flank_le i 0)).const_mul_atTop hb
  filter_upwards [h.eventually_ge_atTop C,(hi.band.higher (Fin.zero_le i)).mem.filter_mono (T.flank_le i 0)] with x hx hy
  change |(a (ord x)).re| ≤ b * |T.re i x|
  exact ((Complex.abs_re_le_norm _).trans (hC _ hy)).trans (hx.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hb.le))

lemma side_exp_link (hr : L.dep r) :
    ∀ᶠ w in L.sideFilter bg J i, ‖coord r w‖ = Real.exp (sideForm (L.coeff r) (bg r) w) := by
  refine ⟨0,?_⟩
  filter_upwards [] with A β m _ B U p T ord K hi
  filter_upwards [hi.background.filter_mono ((T.flank_le i 0).trans (T.zone_le (Fin.zero_le i) 0))] with x hx
  change ‖T.Z r x‖ = _
  rw [← T.modulus_eq,Moving.modulus,T.log_rewrite hr,Complex.add_re,T.layer_re,← hx _ hr]
  simp only [sideForm,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rfl

theorem side_faster (hr : L.dep r) (hi : L.child r ≤ i) (ha : ContinuousOn (bg r) J) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ w in L.sideFilter bg J i,
      Real.exp ((L.coeff r i - c)*height i w) ≤ ‖coord r w‖ ∧
      ‖coord r w‖ ≤ Real.exp ((L.coeff r i + c)*height i w) := by
  have ho := L.side_linear bg (c := L.coeff r) (fun _ h => (L.coeff_le_child h).trans hi) ha
  filter_upwards [L.side_exp_link bg hr,ho.bound hc,(L.side_large bg J i le_rfl).eventually_ge_atTop 0] with w hw hb hp
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs,abs_of_nonneg hp,abs_le] at hb
  rw [hw,Real.exp_le_exp,Real.exp_le_exp]
  constructor <;> linarith

variable {L bg} (P : L.Model bg J)
lemma Model.side_charge (i : Fin (n+1)) :
    ((fun w => (P.charge (Finset.Iic i) w).re) - P.c i • height i) =o[L.sideFilter bg J i] height i := by
  let c := fun j => if j ≤ i then P.c j else 0
  have h := L.side_linear bg (c := c) (i := i) (by intro j hj; by_contra hn; exact hj (ite_eq_right hn)) P.affine.continuousOn
  have hi : c i = P.c i := ite_eq_left le_rfl
  rw [hi] at h
  have he : (fun w => (P.charge (Finset.Iic i) w).re) = sideForm c P.a := by
    funext x
    simp only [Model.charge,sideForm,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      Complex.re_sum,Complex.mul_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,height,c,
      ite_mul,← Finset.sum_filter]
    rw [show Finset.univ.filter (fun j => j ≤ i) = Finset.Iic i by ext; simp]
  rwa [he]

lemma Model.side_charge_order (i : Fin (n+1)) (v : ℕ) {d : ℝ} (hd : d < (v:ℝ)*P.γ*P.c i) :
    Expansion.Estimate (L.sideFilter bg J i) (height i) (Expansion.weight (P.charge (Finset.Iic i)) (-((v:ℝ)*P.γ))) d := by
  apply Expansion.weight_bound
  let a := (v:ℝ)*P.γ
  have ho := (P.side_charge i).const_mul_left a
  filter_upwards [ho.bound (sub_pos.mpr hd),(L.side_large bg J i le_rfl).eventually_ge_atTop 0] with w hw hp
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs,abs_of_nonneg hp,abs_le] at hw
  dsimp only [a] at hw
  linarith only [hw.1]

end Hilbert16.Flags.Layout



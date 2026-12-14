module

public import Hilbert16.Flags.Segment.Tracks
public import Hilbert16.Flags.MaskWeights
public import Hilbert16.Flags.ExponentialJets

@[expose] public section

/-! A finite exponential price at an independent sample
yields a polynomial pole bound on the geometric curve. -/

noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Moving
open TargetFamily Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β}
  {f : Frame α} {n d k : ℕ} {M B A p U C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β × ℂ → Gaussian.Request ι d} {i : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {drift : Option ℝ} {T : L.Moving m A B U p drift}
  {P X : L.TargetFamily (T.points 0 (T.zone i)) B (Y:=ι→ℂ)}
local notation "ℛ" => T.points 0 (T.zone i)

variable {g : β × ℂ → Point n (ι→ℂ)}

open Response
variable {δ : ℝ} {F : β × ℂ → ℂ}
local notation "𝒜" => T.points 0 (T.active i δ)

omit [Fintype ι] in
lemma Tracks.price (h : T.Tracks i g) :
    ∀ᶠ x in ℛ,T.re i x ≤ Response.cost i g Prod.snd x ∧
      Response.cost i g Prod.snd x ≤ T.re i x + 2 + costHeight i x.2 := by
  have he := (h i le_rfl).norm
  rw [norm_zero] at he
  filter_upwards [he.eventually_le_const one_pos] with x hx
  have hv : |((g x).1 i).re - T.re i x| ≤ 1 := (Complex.abs_re_le_norm _).trans hx
  unfold Response.cost
  constructor <;> linarith [(abs_le.mp hv).1,(abs_le.mp hv).2,costHeight_nonneg i x.2]

private lemma inverse_height (i : Fin (n+1)) (z : ℂ) (hz : |z.im| ≤ 1) (k : ℕ) :
    |z.im|^k * Real.exp ((k:ℝ)*costHeight i z) ≤ Real.exp k := by
  rw [Real.exp_nat_mul,← mul_pow,show (k:ℝ) = k * 1 by ring,Real.exp_nat_mul]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  unfold costHeight
  split
  · rw [Real.exp_zero,mul_one];linarith [Real.add_one_le_exp 1]
  rw [Real.exp_log (by positivity)]
  by_cases he : |z.im| = 0
  · rw [he,zero_mul];exact (Real.exp_pos _).le
  rw [mul_add,mul_one,mul_inv_cancel₀ he]
  linarith [Real.add_one_le_exp 1]

omit [Fintype ι] in
theorem Tracks.poleGrowth (h : T.Tracks i g) (hb : ExpBound 𝒜 (Response.cost i g Prod.snd) F) :
    T.PoleGrowth i 0 (T.active i δ) F ∧ (i = Fin.last n → T.Growth i 0 (T.active i δ) F) := by
  obtain ⟨C,hC⟩ := hb
  obtain ⟨k,hk⟩ := exists_nat_ge C
  have hv := T.active_zone i δ 0
  have hu : ∀ᶠ x in 𝒜,‖F x‖ ≤ Real.exp ((k:ℝ)*(T.re i x+2)+k*costHeight i x.2) := by
    filter_upwards [hC,h.price.filter_mono hv,((T.re_large i 0).eventually_ge_atTop 0).filter_mono hv] with x hx hy hz
    refine hx.trans (Real.exp_le_exp.mpr ?_)
    rw [← mul_add]
    exact mul_le_mul hk hy.2 (hz.trans hy.1) (Nat.cast_nonneg _)
  refine ⟨⟨k,k,by positivity,3*(k:ℝ),by positivity,?_⟩,fun hi => ⟨k,by positivity,2*(k:ℝ),by positivity,?_⟩⟩
  · filter_upwards [hu,(T.height_small i 0).filter_mono hv] with x hx hy
    rw [Real.exp_add,mul_comm] at hx
    calc
      _ ≤ |x.2.im|^k * (Real.exp ((k:ℝ)*costHeight i x.2)*Real.exp ((k:ℝ)*(T.re i x+2))) :=
        mul_le_mul_of_nonneg_left hx (by positivity)
      _ ≤ Real.exp k * Real.exp ((k:ℝ)*(T.re i x+2)) := by
        rw [←mul_assoc]
        exact mul_le_mul_of_nonneg_right (inverse_height i _ hy _) (Real.exp_pos _).le
      _ = _ := by rw [←Real.exp_add];congr 1;ring
  filter_upwards [hu] with x hx
  rw [costHeight,ite_eq_left hi,mul_zero,add_zero,mul_add,mul_comm (k:ℝ) 2] at hx
  exact hx

end Hilbert16.Flags.Layout.Moving

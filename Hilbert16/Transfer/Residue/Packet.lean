module

public import Hilbert16.Transfer.Residue.Growth

@[expose] public section

/-! A single holomorphic function sums all opposite charges
on the transverse region where damping controls the loss. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type*}
open scoped Classical
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {L : Letters I} {J : Set Y}
namespace Family
open Residue
variable (F : Family L J) {y : Y} {s : Node}
namespace Small
variable {F} {R : Grid} (h : F.Small R) {H B T δ : ℝ} {n i j m : ℕ}
include h

def damping (_h : F.Small R) (z : ℂ) := Complex.exp (-(R.ω:ℂ)*z)
def entry (i m j : ℕ) (x : (ℂ × ℂ) × Y) := h.piece i m j (x.1.1,x.2)*x.1.2^j
def packet (i m : ℕ) (x : (ℂ × ℂ) × Y) := ∑' j,h.entry i m j x
def ratio (n : ℕ) (δ : ℝ) (x : ℂ × ℂ) := Real.exp (R.ω*h.price n δ x.1)*‖x.2‖
def field (n : ℕ) (δ : ℝ) :=
  {x : ℂ × ℂ | R.Good x.1 ∧ δ < |x.1.im| ∧ h.ratio n δ x < 1/2}

lemma field_open : IsOpen (h.field n δ) := by
  have hr : Continuous (h.ratio n δ) := by unfold ratio price; fun_prop
  exact (R.open_good.preimage continuous_fst).inter ((isOpen_lt continuous_const
    (Complex.continuous_im.comp continuous_fst).abs).inter (isOpen_lt hr continuous_const))

variable (hd : 0 < δ) (hn : 4*(R.ω*i) ≤ F.A*(n+1))
include hd hn
variable {x : (ℂ × ℂ) × Y}

lemma entry_bound (hx : x ∈ h.field n δ ×ˢ J) (m j : ℕ) :
    ‖h.entry i m j x‖ ≤ h.factor n δ * h.ratio n δ x.1 ^ j := by
  rw [entry,norm_mul,norm_pow,ratio,mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.piece_bound hx.1.1 hd hx.1.2.1.le hx.2 hn m j) (by positivity)

omit hn in
lemma entry_hol (hx : x ∈ h.field n δ ×ˢ J) (i m j : ℕ) : AnalyticAt ℂ (h.entry i m j) x := by
  have ha := h.analytic (s := (R.charge i j,m)) hx.1.1 (abs_pos.mp (hd.trans hx.1.2.1)) ⟨_,_,rfl⟩ hx.2
  exact (((ha.comp_of_eq ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd) rfl).div_const).mul
    ((analyticAt_snd.comp analyticAt_fst).pow j))

lemma entry_half (hx : x ∈ h.field n δ ×ˢ J) (m j : ℕ) :
    ‖h.entry i m j x‖ ≤ h.factor n δ * (1/2:ℝ)^j := by
  have he : 0 ≤ h.ratio n δ x.1 := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  exact (h.entry_bound hd hn hx m j).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he hx.1.2.2.le j) h.factor_pos)

theorem packet_hol (m : ℕ) : AnalyticOnNhd ℂ (h.packet i m) (h.field n δ ×ˢ J) :=
  AnalyticSeries.on_open (h.field_open.prod F.openJ)
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left _)
    (fun j _ hx => h.entry_hol hd hx i m j) (fun j _ hx => h.entry_half hd hn hx m j)

theorem tail (hx : x ∈ h.field n δ ×ˢ J) (m N : ℕ) :
    ‖h.packet i m x - ∑ j ∈ Finset.range N, h.entry i m j x‖ ≤
      2*h.factor n δ * h.ratio n δ x.1^N := by
  let d := h.ratio n δ x.1
  have he : 0 ≤ d := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have ht := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hu := (ht.summable.mul_left _).of_norm_bounded (h.entry_half hd hn hx m)
  rw [packet,← hu.sum_add_tsum_nat_add N,add_sub_cancel_left]
  have hb (j) : ‖h.entry i m (j+N) x‖ ≤ (h.factor n δ*d^N)*(1/2:ℝ)^j := by
    refine (h.entry_bound hd hn hx m _).trans ?_
    change h.factor n δ*d^(j+N) ≤ _
    rw [add_comm j N,pow_add,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he hx.1.2.2.le _) (mul_nonneg h.factor_pos (pow_nonneg he _))
  have hv := ((summable_nat_add_iff N).mpr hu).hasSum.norm_le_of_bounded (ht.mul_left _) hb
  exact hv.trans_eq (by unfold d; ring)

end Small
end Family
end Hilbert16.Transfer.Cluster


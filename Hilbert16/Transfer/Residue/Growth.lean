module

public import Hilbert16.Transfer.Residue.Extend

@[expose] public section

/-! Opposite charges have geometric cost. This permits summing
the full tail when the slow action controls the pole losses. -/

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

def scale (_h : F.Small R) (n : ℕ) (δ : ℝ) := (R.costMore F.B.pos n 0 δ).bonus
def factor (n : ℕ) (δ : ℝ) := h.scale n δ^(n+2)*(∑' w,F.B.weightOf w)
def price (n : ℕ) (δ : ℝ) (c : ℂ) := 2*‖c‖/F.A*Real.log (h.scale n δ)
def piece (_h : F.Small R) (i m j : ℕ) (x : ℂ × Y) := F.pole (R.charge i j,m) x / m.factorial

lemma scale_one : 1 ≤ h.scale n δ := (R.costMore F.B.pos _ _ _).large
lemma factor_pos : 0 ≤ h.factor n δ := mul_nonneg (pow_nonneg (zero_le_one.trans h.scale_one) _) (tsum_nonneg F.B.wpos)
lemma price_pos : 0 ≤ h.price n δ c :=
  mul_nonneg (div_nonneg (mul_nonneg zero_le_two (norm_nonneg _)) F.B.pos.le) (Real.log_nonneg h.scale_one)

lemma guard_bound (hc : R.Good c) (hd : 0 < δ) (hv : δ ≤ |c.im|) (ha : a ∈ R.S)
    (hn : 4*a.1 ≤ F.A*(n+1)) :
    ∃ G : Cost F.A, (∀ w, G.Enough a c (L.costs w)) ∧
      G.constant ≤ h.scale n δ^(n+2)*Real.exp (h.price n δ c*R.shift a) := by
  have hp := F.B.pos
  have he := R.positive ha
  let q := 2*‖c‖/F.A * R.shift a
  have hq : 0 ≤ q := mul_nonneg (by positivity) he.2
  let m := ⌈q⌉₊
  have hm := Nat.le_ceil q
  have hm' := (Nat.ceil_lt_add_one hq).le
  change q ≤ (m:ℝ) at hm
  change (m:ℝ) ≤ q+1 at hm'
  have hg : ‖value a c‖ ≤ F.A*((n:ℝ)+m+1)/2 := by
    unfold q at hm
    rw [div_mul_eq_mul_div,div_le_iff₀ hp] at hm
    linarith [(hc.shape ha).2]
  refine ⟨R.costMore hp n m δ,fun w => hc.guard hp hd hv h.rates h.fast w ha (by linarith [he.1]) hg,?_⟩
  let B := h.scale n δ
  have h₁ := h.scale_one (n := n) (δ := δ)
  change B^(n+m+1) ≤ B^(n+2)*_
  have hx : h.price n δ c * R.shift a = q * Real.log B := by unfold price q B; ring
  rw [hx,← Real.exp_log (zero_lt_one.trans_le h₁ : 0 < B),Real.log_exp,← Real.exp_nat_mul,
    ← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp,Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_right hm' (Real.log_nonneg h₁)]

lemma bound (hc : R.Good c) (hd : 0 < δ) (hv : δ ≤ |c.im|) (hy : y ∈ J) (ha : a ∈ R.S)
    (hn : 4*a.1 ≤ F.A*(n+1)) (m : ℕ) :
    ‖F.pole (a,m) (c,y)‖ ≤ m.factorial*h.factor n δ*Real.exp (h.price n δ c*R.shift a) := by
  obtain ⟨G,hG,hg⟩ := h.guard_bound hc hd hv ha hn
  have he (w : List I) : ‖F.poleTerm (a,m) w (c,y)‖ ≤ (m.factorial*G.constant)*F.B.weightOf w :=
    F.scale G hy w (by positivity) ((hG w).project m).2
  have hf := (F.B.summable.mul_left _).of_norm_bounded he
  refine (hf.hasSum.norm_le_of_bounded (F.B.summable.hasSum.mul_left _) he).trans ?_
  unfold factor
  calc
    _ ≤ (m.factorial * (h.scale n δ^(n+2)*Real.exp (h.price n δ c*R.shift a))) * (∑' w,F.B.weightOf w) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg (by positivity)) (tsum_nonneg F.B.wpos)
    _ = _ := by ring

theorem piece_bound (hc : R.Good c) (hd : 0 < δ) (hv : δ ≤ |c.im|) (hy : y ∈ J)
    (hn : 4*(R.ω*i) ≤ F.A*(n+1)) (m j : ℕ) :
    ‖h.piece i m j (c,y)‖ ≤ h.factor n δ*Real.exp (R.ω*h.price n δ c)^j := by
  have hh := h.bound hc hd hv hy (show R.charge i j ∈ R.S from ⟨i,j,rfl⟩) hn m
  rw [R.shift_charge,show h.price n δ c*(R.ω*j)=(j:ℝ)*(R.ω*h.price n δ c) by ring,Real.exp_nat_mul] at hh
  rw [piece,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity)]
  exact hh.trans_eq (by ring)

end Small
end Family
end Hilbert16.Transfer.Cluster


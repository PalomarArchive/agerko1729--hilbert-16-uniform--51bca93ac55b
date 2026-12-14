module

public import Hilbert16.Transfer.Root.Slots

@[expose] public section

/-! Grouping the linearization into ordinary holomorphic
families with a common Gevrey radius. -/

noncomputable section
namespace Hilbert16.Transfer.Sector.Root
open Set Filter Topology Function
variable {I Y : Type} {q Q z w : ℂ} {M b r s t x : ℝ} {σ : Bool}

open Law
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J : Set Y}
  {L : Law I} {ε μ κ : ℝ}
namespace Scene
variable (H : Scene L J b ε μ) (k : Role) (out : Bool) (p : Twig I)
  {y : Y} {v : Args Y}


def price (L : Law I) := (6*200*tax)*Site.extra L.s*Real.exp 3073
lemma price_pos (L : Law I) : 0 < price L := by have := tax_one; have := Site.extra_pos L.pos; unfold price; positivity

lemma reserve (L : Law I) :
    (L.shape (L.level p)).reserve 96 1 (Role.index L k p) ≤ Real.exp (3073+1920*L.extent p) := by
  unfold Profile.reserve
  rw [Real.exp_le_exp]
  have hi : (Role.index L k p : ℝ) ≤ L.extent p := Nat.cast_le.mpr (Role.index_le _ _ _)
  have hv : ((L.level p).1:ℝ)+(L.level p).2 ≤ L.extent p := by exact_mod_cast (L.size_est p).2.2
  have hq : (L.shape (L.level p)).size ≤ L.extent p := by
    simp only [shape,Profile.size,add_zero,← mul_add]
    exact (mul_le_of_le_one_left (by positivity) L.small).trans hv
  linarith

lemma slot_major (hv : v ∈ box J) :
    ‖H.slot k out p v‖*(3*Role.cost L p*(L.shape (L.level p)).reserve 96 1 (Role.index L k p)) ≤
      (price L*8*H.B.W p)*(1/16)^Role.index L k p := by
  let n := Role.index L k p
  let d := (L.extent p:ℝ)
  have h := (H.ready _ hv.1).paid p
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hb : (16:ℝ)^n ≤ Real.exp (16*d) := by
    refine le_trans (pow_le_pow_right₀ (by norm_num) (Role.index_le _ _ _)) ?_
    rw [mul_comm,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 16]) _
  have hp := price_pos L
  have hu := tax_one
  have hf := Site.extra_pos L.pos
  have hm := amount_pos p
  have hr : 0 ≤ (L.shape (L.level p)).reserve 96 1 n := (Real.exp_pos _).le
  rw [one_div_pow,← div_eq_mul_one_div,le_div_iff₀ (by positivity)]
  unfold Role.cost
  calc
    _ ≤ (‖H.coef p v.1‖*2*Real.exp (8*d))*
        (3*((200*tax*Real.exp (200*tax*d))*Real.exp d *Site.extra L.s)*Real.exp (3073+1920*d))*Real.exp (16*d) := by
      gcongr
      · exact H.slot_le k out p hv
      · exact L.amount_le _
      · exact Real.add_one_le_exp _
      exact reserve _ _ _
    _ = price L*‖H.coef p v.1‖*Real.exp ((1945+200*tax)*d) := by
      rw [show (1945+200*tax)*d=8*d+200*tax*d+d+1920*d+16*d by ring]
      simp only [Real.exp_add,price]; ring
    _ ≤ price L * Budget.load L μ (H.g v.1) (H.d v.1) p := by
      unfold Budget.load coef; rw [← mul_assoc]; gcongr; linarith [H.room]
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h.1 hp.le

def packet : Packet (Twig I) (box J) b L.s where
  index := Role.index L k
  D p := L.shape (L.level p)
  K σ := Role.K L b σ k
  M := Role.cost L
  k := 96
  C := 2
  a := 1
  high := Role.high L k
  unit := L.pos.le
  small := L.small
  size := by norm_num
  shift := by norm_num
  pos := by norm_num
  valid σ p := Role.guard _ _ _ _ _
  common σ p := Role.common _ _ _ _ _
  amp := H.slot k out
  openJ := open_box H.openJ
  hol p _ h := H.slot_hol k out p h
  W p := price L*8*H.B.W p
  nonneg p := by have := price_pos L; have := H.B.nonneg p; positivity
  sums := H.B.words.mul_left _
  bound p _ h := H.slot_major k out p h

def rows := (H.packet k out).row

end Scene
end Hilbert16.Transfer.Sector.Root


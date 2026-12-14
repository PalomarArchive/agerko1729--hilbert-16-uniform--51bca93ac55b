module

public import Hilbert16.Transfer.Annulus.Price

@[expose] public section

/-! Sectorial inverse-power jets after collecting all the
transport words of one endpoint charge. -/

noncomputable section
namespace Hilbert16.Transfer.Sector.Annulus
open Set Filter Topology Function
variable {I Y : Type} {q Q z w : ℂ} {M b r s t x : ℝ} {σ : Bool}

open Site (edge extra extra_nonneg common_le)
variable {L : Law I} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J : Set Y} {ε μ : ℝ}
namespace Scene
variable (H : Scene L J ε μ) (out : Bool) (n : ℕ) (p : Path I) (i : Band L out n)
  {v : Args Y} {y : Y}

def price := (2*space L.G^(4*n))*L.priceK n*H.B.T^n
lemma price_pos : 0 < H.price n := by
  have ht : 1 ≤ H.B.T := H.B.ticket_one
  have hs := spacious L.G
  have hp := L.priceK_pos n
  unfold price; positivity

lemma major (hv : v ∈ box J L.G) :
    ‖H.slot out n i.val v‖*(3*L.amount i.val*(L.shape i.val).reserve L.G.shift (extra L.G n) (L.index i.val)) ≤
      H.price n * H.B.weight i.val * (1/16)^L.index i.val := by
  let p := i.val
  let m := L.index p
  let d := (L.extent p:ℝ)
  have hb : (16:ℝ)^m ≤ Real.exp (16*d) := by
    refine le_trans (pow_le_pow_right₀ (by norm_num) (L.limits p).1) ?_
    rw [mul_comm,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 16]) _
  have ht : ‖H.tag p v.1.1‖*Real.exp (μ*d) ≤ H.B.T^n*H.B.weight p :=
    ((H.ready _ hv.1.1).fit p i.2.1).1.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ H.B.ticket_one (L.finite_budget p i.2.1 n (band i)).2.2.2) (H.B.weight_nonneg p))
  have hp := spacious L.G
  have ha := L.priceK_pos n
  have hm := L.amount_nonneg i.val
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hr : 0 ≤ (L.shape i.val).reserve L.G.shift (extra L.G n) (L.index i.val) := (Real.exp_pos _).le
  rw [one_div_pow,← div_eq_mul_one_div,le_div_iff₀ (by positivity)]
  calc
    _ ≤ (‖H.tag p v.1.1‖*(2*space L.G^(4*n))*Real.exp (8*d))*
        (L.priceK n*Real.exp (L.loss*d))*Real.exp (16*d) := by
      gcongr ?_ * ?_ * ?_
      · exact H.slot_le out n i hv
      exact L.bound p n i.2.1 (band i)
    _ = (2*space L.G^(4*n))*L.priceK n*(‖H.tag p v.1.1‖*Real.exp ((L.loss+24)*d)) := by
      rw [show (L.loss+24)*d=8*d+L.loss*d+16*d by ring,Real.exp_add,Real.exp_add]; ring
    _ ≤ (2*space L.G^(4*n))*L.priceK n*(‖H.tag p v.1.1‖*Real.exp (μ*d)) := by gcongr; linarith [H.room]
    _ ≤ _ := by unfold price; rw [mul_assoc _ (H.B.T^n)]; exact mul_le_mul_of_nonneg_left ht (by positivity)

def packet : Packet (Band L out n) (box J L.G) L.G.reach L.G.s where
  index i := L.index i.val
  D i := L.shape i.val
  K σ i := L.parameter σ i.val
  M i := L.amount i.val
  k := L.G.shift
  C := L.G.width
  a := extra L.G n
  high i := L.high i.val n (band i)
  unit := L.G.pos.le
  small := L.G.small
  size := L.G.room.1
  shift := by linarith [L.G.room.1,L.G.room.2]
  pos := extra_nonneg _ _
  valid σ i := L.parameter_guard _ σ
  common σ i := L.parameter_common _ σ true
  amp i := H.slot out n i.val
  openJ := (Root.open_box H.openJ).prod (Metric.isOpen_ball.prod Metric.isOpen_ball)
  hol i _ h := H.slot_hol out n i.val h
  W i := H.price n*H.B.weight i.val
  nonneg i := mul_nonneg (H.price_pos n).le (H.B.weight_nonneg _)
  sums := (H.B.paid.1.comp_injective Subtype.val_injective).mul_left _
  bound i _ h := H.major out n i h

def rows := (H.packet out n).row

end Scene
end Hilbert16.Transfer.Sector.Annulus

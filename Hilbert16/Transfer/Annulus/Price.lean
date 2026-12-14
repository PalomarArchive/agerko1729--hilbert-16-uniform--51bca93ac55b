module

public import Hilbert16.Transfer.Annulus.Slots

@[expose] public section

/-! Bounds for the ordinary arguments on a domain independent
of the endpoint order. -/

noncomputable section
namespace Hilbert16.Transfer.Sector.Annulus
open Set Filter Topology Function
variable {I Y : Type} {q Q z w : ℂ} {M b r s t x : ℝ} {σ : Bool}

open Site (edge extra extra_nonneg common_le)
variable {L : Law I} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J : Set Y} {ε μ : ℝ}
namespace Scene
variable (H : Scene L J ε μ) (out : Bool) (n : ℕ) (p : Path I) (i : Band L out n)
  {v : Args Y} {y : Y}

lemma wave_le (G : Grid) (c : Charge) {x r : ℂ} (hx : ‖x‖ ≤ 2) (hr : ‖r‖ ≤ 2) (hr' : 1/2 ≤ ‖r‖) :
    ‖wave G c out x r‖ ≤ (4:ℝ)^G.size c := by
  have hb : ‖r⁻¹‖ ≤ 2 := by rw [norm_inv,inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  rw [show (4:ℝ)=2^2 by norm_num,← pow_mul]
  unfold wave
  split_ifs
  · have hu : (c.low+c.a)+(c.high+G.K*c.count)+(c.low+c.a+c.b) ≤ 2*G.size c := by
      unfold Grid.size; omega
    refine le_trans ?_ (pow_le_pow_right₀ (by norm_num) hu)
    simp only [norm_mul,norm_pow,pow_add]; gcongr
  have hv : G.K*c.right ≤ G.K*c.count := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  have he : 2*G.K*c.right-c.b ≤ 2*G.size c := by rw [mul_assoc]; unfold Grid.size; omega
  rw [norm_pow]
  exact (pow_le_pow_left₀ (norm_nonneg _) hx _).trans (pow_le_pow_right₀ (by norm_num) he)

lemma slot_le (hv : v∈box J L.G) :
    ‖H.slot out n i.val v‖ ≤ ‖H.tag i.val v.1.1‖*(2*space L.G^(4*n))*Real.exp (8*L.extent i.val) := by
  let p := i.val
  let c := L.level p
  let d := L.extent p
  let t := space L.G
  have hc := L.finite_budget p i.2.1 n (band i)
  have hz := L.size p
  have ht : 2 ≤ t := spacious _
  have hu : c.down ≤ n := hc.2.1
  have h₁ : ‖wave L.G c out v.1.2.1 v.1.2.2.1‖ ≤ (4:ℝ)^d :=
    (wave_le out _ _ hv.1.2.1.le hv.1.2.2.2.1.le hv.1.2.2.1.le).trans
      (pow_le_pow_right₀ (by norm_num) ((Nat.le_add_right _ _).trans hz.1))
  have h₂ : ‖v.1.2.2.2‖^L.degree p ≤ (2:ℝ)^(d+1) :=
    (pow_le_pow_left₀ (norm_nonneg _) hv.1.2.2.2.2.le _).trans (pow_le_pow_right₀ (by norm_num) (by unfold d; omega))
  have h₃ : ‖v.2.1‖^(n-c.up+c.down) ≤ t^(2*n) :=
    (pow_le_pow_left₀ (norm_nonneg _) ((mem_ball_zero_iff.mp hv.2.1).le.trans ht) _).trans
      (pow_le_pow_right₀ (by linarith) (by omega))
  have h₄ : ‖v.1.2.1‖^(n-logs p) ≤ t^n :=
    (pow_le_pow_left₀ (norm_nonneg _) (hv.1.2.1.le.trans ht) _).trans (pow_le_pow_right₀ (by linarith) (by omega))
  have h₅ : ‖v.2.2‖^logs p ≤ t^n :=
    (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp hv.2.2).le _).trans (pow_le_pow_right₀ (by linarith) hc.2.2.1)
  have h₆ : (8:ℝ)^d ≤ Real.exp (8*d) := by
    rw [mul_comm,Real.exp_nat_mul]; gcongr; linarith [Real.add_one_le_exp 8]
  change ‖H.slot out n p v‖ ≤ ‖H.tag p v.1.1‖*(2*t^(4*n))*Real.exp (8*d)
  simp only [slot,norm_mul,norm_pow]
  calc
    _ ≤ ‖H.tag p v.1.1‖ * 4^d*2^(d+1)*t^(2*n)*t^n*t^n := by gcongr
    _ = ‖H.tag p v.1.1‖*(2*t^(4*n))*8^d := by
      rw [show 4*n=2*n+n+n by omega,pow_add,pow_add,pow_succ,show (8:ℝ)=4*2 by norm_num,mul_pow]; ring
    _ ≤ _ := by gcongr

end Scene
end Hilbert16.Transfer.Sector.Annulus

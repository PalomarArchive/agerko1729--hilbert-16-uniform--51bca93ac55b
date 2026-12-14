module

public import Hilbert16.Transfer.Rapid.Holomorphic
public import Hilbert16.Transfer.Rapid.Limit
public import Hilbert16.Transfer.Relative.Approx

@[expose] public section

/-! Summation of the slow degrees commutes with both fixed
and smooth truncation in the fast slope. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type*}
open scoped Classical
namespace Rapid
variable {L : Letters I} {ω : ℝ} {j i m n : ℕ}
open Residue
variable {δ B : ℝ} {N : ℕ} {u : Charge}
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {J : Set Y} {F : Family L J} {y : Y} {C d A T : ℝ} {w : List I}
namespace Scheme
variable (P : Scheme F ω)
include P

open Relative Gevrey
variable {x : Base Y}

def jetColumn (i j m : ℕ) : Column J (P.jet i j m) where
  C := P.budget i j
  K := P.speed
  base := P.speed_pos.le
  pref := P.budget_pos _ _
  hol k := P.jet_hol i j m k
  bound k _ hy := P.jet_bound hy i j m k

lemma at_origin (i n : ℕ) (y : Y) : P.jetPacket i n (0,y) = P.jet i 0 0 n y := by
  unfold jetPacket
  rw [tsum_eq_single 0]
  · simp [jetDegree,blend,degrees]
  intro j hj
  simp [jetDegree,blend,hj]

variable (hx : x ∈ P.BaseDomain 1 i)
include hx

lemma sum_degree (W : ℕ → ℂ) (s : Finset ℕ) :
    HasSum (fun j => blend j (fun m => ∑ k ∈ s,W k*P.jet i j m k x.2) x.1)
      (∑ k ∈ s,W k*P.jetPacket i k x) := by
  have he (j) : blend j (fun m => ∑ k ∈ s,W k*P.jet i j m k x.2) x.1 = ∑ k ∈ s,W k*P.jetDegree i k j x := by
    simp only [jetDegree,blend,Finset.sum_mul,Finset.mul_sum,mul_assoc]
    rw [Finset.sum_comm]
  simp only [he]
  exact hasSum_sum (fun k _ => (P.jetPowers hx k).sums.mul_left (W k))

lemma packet_error (hc : 4 < |(c⁻¹).im|) (N : ℕ) :
    ‖P.packet i (c,x)-terms (P.jetPacket i) N (c,x)‖ ≤ major (4*P.budget i 0) (P.speed*‖c‖) N := by
  let u := fun j m => P.piece i j m (c,x.2)-terms (P.jet i j m) N (c,x.2)
  have hb : SumBound (major (2*P.budget i 0) (P.speed*‖c‖) N) (3*rate ω 1 i*‖x.1.1‖)
      (fun j => blend j (u j) x.1) := by
    refine blends hx.1.le (P.rate_pos i).le hx.2.1.le fun j m => ?_
    refine (P.jet_error hx.2.2 i j m N hc.le).trans_eq ?_
    rw [P.budget_eq i j]; unfold major; ring
  have hu : (c,x) ∈ P.Domain 1 i := ⟨⟨one_pos,le_rfl,by linarith,Or.inr hc⟩,hx⟩
  have hh := (P.powers hu le_rfl).sums.sub (P.sum_degree hx (fun k => c^k) (Finset.range N))
  have he : HasSum (fun j => blend j (u j) x.1) (P.packet i (c,x)-terms (P.jetPacket i) N (c,x)) := by
    simpa only [u,blend,entry,packet,terms,jets,sub_mul,Finset.sum_sub_distrib,mul_comm (c^_)] using hh
  rw [← he.tsum_eq]
  exact hb.price.trans_eq (by unfold major; ring)

lemma approx_sum (v : ℝ) :
    HasSum (fun j => blend j (fun m => approx v (P.jet i j m) (c,x.2)) x.1)
      (approx v (P.jetPacket i) (c,x)) := by
  have h := P.sum_degree hx (fun k => gate v k*c^k) (Finset.range ⌈v⌉₊)
  simpa only [approx,Gevrey.truncate,Gevrey.sum,enabled,jets,mul_assoc,mul_comm (c^_)] using h

lemma approx_tail {X : ℝ} (hc : ‖c‖*X ≤ B) (hv : Order (P.speed*B) δ X) (N : ℕ) :
    ‖approx (δ*X) (P.jetPacket i) (c,x) -
      ∑ j ∈ Finset.range N,blend j (fun m => approx (δ*X) (P.jet i j m) (c,x.2)) x.1‖ ≤
      (4*P.budget i 0)*(3*rate ω 1 i*‖x.1.1‖)^N := by
  have hb : SumBound (2*P.budget i 0) (3*rate ω 1 i*‖x.1.1‖)
      (fun j => blend j (fun m => approx (δ*X) (P.jet i j m) (c,x.2)) x.1) := by
    refine blends hx.1.le (P.rate_pos i).le hx.2.1.le fun j m => ?_
    have hh : ‖approx (δ*X) (P.jet i j m) (c,x.2)‖ ≤ 2*P.budget i j :=
      hv.bounded (P.budget_pos i j) (fun k _ => (P.jetColumn i j m).bound_at hc hx.2.2 hv.size k)
    rw [P.budget_eq i j,← mul_assoc] at hh
    exact hh
  rw [← (P.approx_sum hx _).tsum_eq]
  exact (hb.tail N).trans_eq (by ring)

end Scheme
end Rapid
end Hilbert16.Transfer.Cluster


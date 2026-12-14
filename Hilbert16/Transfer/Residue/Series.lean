module

public import Hilbert16.Transfer.Residue.Jet
public import Hilbert16.Transfer.Residue.Reach

@[expose] public section

/-! On the transverse sector the opposite-charge packet has
a Gevrey expansion uniform in the independent damping variable. -/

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
open Slow Metric
variable {e : ℝ} {D : ℂ}

def jetEntry (n i m d j : ℕ) (x : ℂ × Y) := h.jet n i m j d x.2 * x.1^j
def jetPacket (n i m d : ℕ) (x : ℂ × Y) := ∑' j,h.jetEntry n i m d j x

omit h in
private lemma geometric : HasSum (fun j : ℕ => (1/2:ℝ)^j) 2 := by
  convert hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) using 1
  norm_num

omit h in
private lemma damp_bound {C : ℝ} {a : ℂ} (hD : ‖D‖ ≤ 1/2) (ha : ‖a‖ ≤ C) (j : ℕ) :
    ‖a*D^j‖ ≤ C*(1/2:ℝ)^j := by
  rw [norm_mul,norm_pow]
  exact mul_le_mul ha (pow_le_pow_left₀ (norm_nonneg _) hD _) (by positivity) ((norm_nonneg _).trans ha)

variable (he : F.Reach e) (hi : R.ω*i ≤ F.A*n)
include he hi

lemma jetPacket_sum (hy : y ∈ J) (hD : ‖D‖ ≤ 1/2) (m d : ℕ) :
    HasSum (fun j => h.jetEntry n i m d j (D,y)) (h.jetPacket n i m d (D,y)) :=
  ((geometric.summable.mul_left _).of_norm_bounded (fun j => damp_bound hD (h.jet_bound he hi hy m j d) j)).hasSum

lemma jetPacket_hol (m d : ℕ) :
    AnalyticOnNhd ℂ (h.jetPacket n i m d) (ball 0 (1/2) ×ˢ J) :=
  AnalyticSeries.on_open (isOpen_ball.prod F.openJ) (geometric.summable.mul_left _)
    (fun j _ hx => ((h.jet_hol he hi m j d _ hx.2).comp_of_eq analyticAt_snd rfl).mul (analyticAt_fst.pow j))
    (fun j _ hx => damp_bound (mem_ball_zero_iff.mp hx.1).le (h.jet_bound he hi hx.2 m j d) j)

lemma jetPacket_bound (hy : y ∈ J) (hD : ‖D‖ ≤ 1/2) (m d : ℕ) :
    ‖h.jetPacket n i m d (D,y)‖ ≤ Gevrey.major (2*h.total n e) (h.speed e) d := by
  refine ((h.jetPacket_sum he hi hy hD m d).norm_le_of_bounded (geometric.mul_left _)
    (fun j => damp_bound hD (h.jet_bound he hi hy m j d) j)).trans_eq ?_
  unfold Gevrey.major; ring

variable (hy : y ∈ J) (hD : ‖D‖ ≤ 1/2) (hc : c ≠ 0) (ho : ‖c‖ ≤ 1) (hv : Grid.vertical c)
include hy hD hc ho hv

lemma packet_sum (m : ℕ) :
    HasSum (fun j => c^n*h.entry i m j ((c,D),y)) (c^n*h.packet i m ((c,D),y)) := by
  have hh (j) : ‖c^n*h.entry i m j ((c,D),y)‖ ≤ (2*h.total n e)*(1/2:ℝ)^j := by
    have ha := h.jet_error he hi hy m j 0 hc ho hv
    simp only [Finset.range_zero,Finset.sum_empty,sub_zero,Gevrey.major,pow_zero,Nat.factorial_zero,Nat.cast_one,mul_one] at ha
    rw [entry,← mul_assoc]
    exact damp_bound hD ha j
  simpa only [packet,tsum_mul_left] using ((geometric.summable.mul_left _).of_norm_bounded hh).hasSum

theorem packet_error (m d : ℕ) :
    ‖c^n*h.packet i m ((c,D),y) - ∑ k ∈ Finset.range d,h.jetPacket n i m k (D,y)*c^k‖ ≤
      Gevrey.major (4*h.total n e) (h.speed e*‖c‖) d := by
  have ha := (h.packet_sum he hi hy hD hc ho hv m).sub
    (hasSum_sum (s := Finset.range d) (fun k _ => (h.jetPacket_sum he hi hy hD m k).mul_right (c^k)))
  refine (ha.norm_le_of_bounded (geometric.mul_left (Gevrey.major (2*h.total n e) (h.speed e*‖c‖) d)) ?_).trans_eq ?_
  · intro j
    have ht := damp_bound hD (h.jet_error he hi hy m j d hc ho hv) j
    rw [sub_mul,Finset.sum_mul] at ht
    simpa only [entry,jetEntry,mul_assoc,mul_comm,mul_left_comm] using ht
  unfold Gevrey.major; ring

end Small
end Family
end Hilbert16.Transfer.Cluster


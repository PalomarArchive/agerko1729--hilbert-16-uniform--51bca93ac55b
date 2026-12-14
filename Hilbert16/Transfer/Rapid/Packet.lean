module

public import Hilbert16.Transfer.Rapid.Blend

@[expose] public section

/-! Grouping slow charges together within each fast degree. -/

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

def amp (ω : ℝ) (z : ℂ) := z^2*Complex.exp (-(ω:ℂ)*z)
def amps (ω : ℝ) (z : ℂ) := (amp ω z,z⁻¹)
def expMode (i : ℕ) (z : ℂ) := Complex.exp (-(i:ℂ)*z)
abbrev Args (Y : Type) := ℂ × ((ℂ × ℂ) × Y)

lemma cancel_power (hz : z ≠ 0) (hm : m ∈ degrees j) :
    (amp ω z)^j*z⁻¹^(2*j-m) = Complex.exp (-((ω*j:ℝ):ℂ)*z)*z^m := by
  rw [amp,mul_pow,← pow_mul,← Complex.exp_nat_mul,inv_pow,mul_right_comm,← pow_sub₀ _ hz (Nat.sub_le _ _),
    Nat.sub_sub_self (mem_degrees.mp hm),mul_comm]
  congr 2; push_cast; ring

lemma norm_amp (ω : ℝ) (z : ℂ) : ‖amp ω z‖ = ‖z‖^2*Real.exp (-ω*z.re) := by
  simp [amp,Complex.norm_exp,Complex.mul_re]

namespace Scheme
variable (P : Scheme F ω)
include P

def entry (i j : ℕ) (x : Args Y) := blend j (fun m => P.piece i j m (x.1,x.2.2)) x.2.1
def packet (i : ℕ) (x : Args Y) := ∑' j,P.entry i j x
def phase (_P : Scheme F ω) (c z : ℂ) (y : Y) : Args Y := (c⁻¹,amps ω z,y)

lemma read_entry (hz : z ≠ 0) (i j : ℕ) :
    ∑ m ∈ degrees j, F.pole (label ω i j,m) (c,y)*kernel (basis (label ω i j,m)) (c,z) =
      expMode i (c*z)*P.entry i j (P.phase c z y) := by
  unfold entry blend
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have ht : Complex.exp (-value (label ω i j) c*z) =
      expMode i (c*z)*Complex.exp (-((ω*j:ℝ):ℂ)*z) := by
    rw [expMode,← Complex.exp_add]; congr 1
    simp only [value,label,Complex.ofReal_natCast]; ring
  rw [basis,Cluster.repeated,ht]
  simp only [phase,amps,piece,inv_inv]
  rw [mul_assoc (F.pole _ _ / _),cancel_power hz hm]
  ring

theorem read (hz : z ≠ 0) (i j : ℕ) :
    F.keep (indices ω i j) ((c,z),y) =
      ∑ a ∈ Finset.range (i+1), expMode a (c*z)*∑ b ∈ Finset.range (j+1), P.entry a b (P.phase c z y) := by
  rw [Family.keep,grouped P.pos]
  simp only [Finset.mul_sum,P.read_entry hz]

variable {x : Args Y}
def Domain (_P : Scheme F ω) (δ : ℝ) (i : ℕ) := {x : Args Y | Region δ x.1⁻¹ ∧
  ‖x.2.1.2‖ < 1 ∧ 3*rate ω δ i*‖x.2.1.1‖ < 1/2 ∧ x.2.2 ∈ J}

lemma powers (hx : x ∈ P.Domain δ i) (hn : n ≤ i) :
    SumBound (rate ω δ i*∑' w,F.B.weightOf w) (3*rate ω δ i*‖x.2.1.1‖) (fun j => P.entry n j x) := by
  have hp := rate_one P.pos hx.1.pos hx.1.short i
  refine blends hx.2.1.le (zero_le_one.trans hp) hx.2.2.1.le fun j m => ?_
  exact (P.piece_bound hx.1 hx.2.2.2 hn j m).trans_eq (by rw [pow_succ]; ring)

end Scheme
end Rapid
end Hilbert16.Transfer.Cluster

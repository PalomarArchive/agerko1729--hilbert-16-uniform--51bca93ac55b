module

public import Hilbert16.Transfer.Residue.Packet

@[expose] public section

/-! Group equal principal charges and sum the opposite
charges as a convergent power series in the damping. -/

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

def degrees (_h : F.Small R) (i : ℕ) := Finset.range (⌊R.ω*i/(2*F.A)⌋₊+1)

lemma mem_degrees : m ∈ h.degrees i ↔ 2*F.A*m ≤ R.ω*i := by
  have hp := F.B.pos
  have hr := R.pos
  rw [degrees,Finset.mem_range,Nat.lt_succ_iff,Nat.le_floor_iff (by positivity),
    le_div_iff₀ (by positivity),mul_comm (m:ℝ)]

lemma grouped (N B : ℕ) (f : Node → ℂ) :
    ∑ s ∈ R.cut F.B.pos (R.ω*N) (R.ω*B), f s =
      ∑ i ∈ Finset.range (N+1), ∑ m ∈ h.degrees i, ∑ j ∈ Finset.range (B+1), f (R.charge i j,m) := by
  let s := Finset.range (N+1)
  let t := fun i => (h.degrees i).product (Finset.range (B+1))
  let u : (Σ _ : ℕ, ℕ × ℕ) → Node := fun x => (R.charge x.1 x.2.2,x.2.1)
  have ha : ∀ x ∈ s.sigma t, u x ∈ R.cut F.B.pos (R.ω*N) (R.ω*B) := by
    rintro ⟨i,m,j⟩ he
    obtain ⟨hi,hm,hj⟩ := (show i ≤ N ∧ m ∈ h.degrees i ∧ j ≤ B by simpa [s,t] using he)
    exact (R.mem_cut _ _ _ _).mpr ⟨⟨_,_,rfl⟩,mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi) R.pos.le,
      by simpa [u] using mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) R.pos.le,h.mem_degrees.mp hm⟩
  have hi : Function.Injective u := by
    rintro ⟨i,m,j⟩ ⟨k,n,l⟩ he
    have e : R.charge i j = R.charge k l := congrArg Prod.fst he
    have e' : m=n := congrArg Prod.snd he
    have hj := congrArg R.shift e
    rw [R.shift_charge,R.shift_charge] at hj
    have hx : i=k := Nat.cast_injective (mul_left_cancel₀ R.pos.ne' (congrArg Prod.fst e))
    have hy : j=l := Nat.cast_injective (mul_left_cancel₀ R.pos.ne' hj)
    rw [hx,hy,e']
  have he : R.cut F.B.pos (R.ω*N) (R.ω*B) = (s.sigma t).image u := by
    ext ⟨a,m⟩
    rw [Finset.mem_image]
    constructor
    · intro hm
      obtain ⟨⟨i,j,rfl⟩,h₁,h₂,h₃⟩ := (R.mem_cut _ _ _ _).mp hm
      rw [R.shift_charge] at h₂
      have hi : i ≤ N := Nat.cast_le.mp (le_of_mul_le_mul_left h₁ R.pos)
      have hj : j ≤ B := Nat.cast_le.mp (le_of_mul_le_mul_left h₂ R.pos)
      have hm' : m ∈ h.degrees i := h.mem_degrees.mpr h₃
      exact ⟨⟨i,m,j⟩,by simp [s,t,hi,hj,hm'],rfl⟩
    rintro ⟨x,hx,h'⟩
    rw [← h']
    exact ha x hx
  rw [he,Finset.sum_image hi.injOn,Finset.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Finset.sum_product _ _ _

def prefactor (_h : F.Small R) (i m : ℕ) (c z : ℂ) := Complex.exp (-value (R.charge i 0) c*z)*z^m

lemma read_entry (i m j : ℕ) (c z : ℂ) (y : Y) :
    F.pole (R.charge i j,m) (c,y)*kernel (basis (R.charge i j,m)) (c,z) =
      h.prefactor i m c z*h.entry i m j ((c,h.damping (c*z)),y) := by
  have ht : Complex.exp (-value (R.charge i j) c*z) =
      Complex.exp (-value (R.charge i 0) c*z)*h.damping (c*z)^j := by
    rw [damping,← Complex.exp_nat_mul,← Complex.exp_add]
    congr 1
    simp only [Grid.charge,value,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_natCast,Nat.cast_zero,Complex.ofReal_zero]
    ring
  rw [basis,Cluster.repeated,ht]
  unfold prefactor entry piece
  ring

theorem read (N B : ℕ) (c z : ℂ) (y : Y) :
    F.keep (R.cut F.B.pos (R.ω*N) (R.ω*B)) ((c,z),y) =
      ∑ i ∈ Finset.range (N+1), ∑ m ∈ h.degrees i, h.prefactor i m c z *
        ∑ j ∈ Finset.range (B+1), h.entry i m j ((c,h.damping (c*z)),y) := by
  rw [keep,h.grouped]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => h.read_entry i m j c z y

end Small
end Family
end Hilbert16.Transfer.Cluster


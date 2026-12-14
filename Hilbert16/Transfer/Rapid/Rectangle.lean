module

public import Hilbert16.Transfer.Rapid.Fee

@[expose] public section

/-! A rectangular selection retains all modes of given
fast degree and slow charge up to order twice that charge. -/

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

def degrees (j : ℕ) := Finset.range (2*j+1)
@[simp] lemma mem_degrees : m ∈ degrees j ↔ m ≤ 2*j := by simp [degrees]

abbrev Slot := ℕ × (Σ _ : ℕ, ℕ)
def node (ω : ℝ) (s : Slot) : Node := (label ω s.1 s.2.1,s.2.2)
def slots (i j : ℕ) := (Finset.range (i+1)).product ((Finset.range (j+1)).sigma degrees)
def indices (ω : ℝ) (i j : ℕ) := (slots i j).image (node ω)

lemma injective (hp : 0 < ω) : Function.Injective (node ω) := by
  rintro ⟨a,b,k⟩ ⟨s,t,r⟩ he
  have hg := congrArg Prod.fst he
  have he' : k=r := congrArg Prod.snd he
  have hh : a=s := Nat.cast_injective (congrArg Prod.snd hg)
  have hv : b=t := Nat.cast_injective (mul_left_cancel₀ hp.ne' (congrArg Prod.fst hg))
  rw [he',hh,hv]

lemma grouped (hp : 0 < ω) (i j : ℕ) (f : Node → ℂ) :
    ∑ s ∈ indices ω i j, f s =
      ∑ a ∈ Finset.range (i+1),∑ b ∈ Finset.range (j+1),∑ k ∈ degrees b, f (label ω a b,k) := by
  rw [indices,Finset.sum_image (injective hp).injOn,slots]
  refine (Finset.sum_product _ _ _).trans ?_
  exact Finset.sum_congr rfl fun a _ => Finset.sum_sigma _ _ _

namespace Scheme
variable (P : Scheme F ω)
include P

lemma degree {s : Node} (h : (basis s).Subperm (L.costs w)) :
    ∃ i j, s.1=label ω i j ∧ s.2 ∈ degrees j := by
  obtain ⟨a,ha,_⟩ := P.toLayers.mem (h.subset (by simp [basis] : s.1 ∈ basis s))
  refine ⟨a.degree,a.slow,ha.symm,mem_degrees.mpr ?_⟩
  have ht := Grid.multiplicity (P.toLayers.fast (A := ω/4) (by linarith)) h
  rw [← ha] at ht
  change 2*(ω/4)*s.2 ≤ ω*a.slow at ht
  have he : (s.2:ℝ) ≤ 2*a.slow := le_of_mul_le_mul_left (by linarith) P.pos
  exact_mod_cast he

variable (hz : Zone F.A T c z) (h : Region δ c) (hy : y ∈ J)
include hz h hy

theorem finite_error (hi : d ≤ i*(c*z).re) (hj : d ≤ ω*j*z.re) :
    ‖F.endpt ((c,z),y)-F.keep (indices ω i j) ((c,z),y)‖ ≤
      (rate ω δ i^(j+1)*∑' w,F.B.weightOf w)*Real.exp (-d/2) := by
  rw [rate,← pow_mul]
  refine P.residue_estimate hy hz (abs_pos.mp (h.pos.trans h.across)) (base_one P.pos h.pos h.short i) ?_ ?_
  · intro s hs w
    obtain ⟨⟨u,v,k⟩,hh,rfl⟩ := Finset.mem_image.mp hs
    have ht : u ≤ i ∧ v ≤ j ∧ k ∈ degrees v := by simpa [slots] using hh
    exact h.guards P.toLayers ht.1 ht.2.1 _
  intro s w hs hh
  obtain ⟨u,v,hu,hv⟩ := P.degree hs
  rw [total_expand,hu] at hh
  change ω*v*z.re + (u:ℝ)*(c*z).re < d at hh
  have hz' := hz.1.trans hz.2.2.1
  have hw := hz.2.2.2.1
  have hp := P.pos
  have ha : u ≤ i := Nat.cast_le.mp (le_of_mul_le_mul_right (by linarith [show 0 ≤ ω*v*z.re by positivity]) hw)
  have hb : v ≤ j := Nat.cast_le.mp (le_of_mul_le_mul_right (by linarith [show 0 ≤ (u:ℝ)*(c*z).re by positivity]) (mul_pos hp hz'))
  exact Finset.mem_image.mpr ⟨(u,⟨v,s.2⟩),by simp [slots,ha,hb,hv],Prod.ext hu.symm rfl⟩

end Scheme
end Rapid
end Hilbert16.Transfer.Cluster

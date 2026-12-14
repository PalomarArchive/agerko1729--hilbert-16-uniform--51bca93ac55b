module

public import Hilbert16.Transfer.Rapid.Guard

@[expose] public section

/-! Weighted deletion. Each of the two charges in the
divisor accounts for the state factor of the other term. -/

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

def fee (B : ℝ) (N : ℕ) (l : List Charge) := B^(min l.length N)

structure Cut (B : ℝ) (N : ℕ) (c : ℂ) (u : Charge) (l : List Charge) where
  b : Charge
  xs : List Charge
  perm : l.Perm (u::b::xs)
  gap : mass b+mass u ≤ distance c b u * (if l.length ≤ N then B else 1)

lemma Guard.cut (h : Guard B N c u l) (hu : u ∈ l) (hm : ∃ b ∈ l, b ≠ u) :
    Nonempty (Cut B N c u l) := by
  obtain ⟨b,hb,he⟩ := h.budget _ (.refl _) hu hm
  have hv : b ≠ u := by rintro rfl; simp [distance] at he; linarith [mass_pos b]
  obtain ⟨xs,hx⟩ := separate hu hb hv
  exact ⟨b,xs,hx,he⟩

namespace Cut
variable (p : Cut B N c u l)

lemma left : (u::p.xs).Subperm l := (List.Sublist.cons_cons _ (List.sublist_cons_self _ _)).subperm.trans p.perm.symm.subperm
lemma right : (p.b::p.xs).Subperm l := List.subperm_cons_self.trans p.perm.symm.subperm
lemma short (a : Charge) : (a::p.xs).length < l.length := by rw [p.perm.length_eq]; simp

def den (z : ℂ) := value p.b z - value u z
lemma ne : p.den c ≠ 0 := by
  intro h
  have hg := p.gap
  change _ ≤ ‖p.den c‖*_ at hg
  rw [h,norm_zero,zero_mul] at hg
  linarith [mass_pos p.b,mass_pos u]

lemma step : fee B N l = fee B N (u::p.xs)*(if l.length ≤ N then B else 1) := by
  have he : l.length=(u::p.xs).length+1 := p.perm.length_eq
  unfold fee
  split
  · rename_i h; rw [min_eq_left h,min_eq_left (by omega),he,pow_succ]
  rw [min_eq_right (by omega),min_eq_right (by omega),mul_one]

lemma bound {v x y : ℂ} {C : ℝ} (hx : ‖x‖*load (u::p.xs) ≤ C*fee B N (u::p.xs))
    (hy : ‖y‖*load (p.b::p.xs) ≤ C*fee B N (p.b::p.xs)) (hv : p.den c*v=x-y) :
    ‖v‖*load l ≤ C*fee B N l := by
  let D := C*fee B N (u::p.xs)
  have hD : 0 ≤ D := (mul_nonneg (norm_nonneg _) (load_pos _).le).trans hx
  have hg := mul_le_mul_of_nonneg_left p.gap hD
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr p.ne)
  rw [← mul_assoc,← norm_mul,hv,p.step]
  change ‖y‖*load (p.b::p.xs) ≤ D at hy
  calc
    _ ≤ (‖x‖+‖y‖)*load l := mul_le_mul_of_nonneg_right (norm_sub_le _ _) (load_pos _).le
    _ = ‖x‖*load (u::p.xs)*mass p.b+‖y‖*load (p.b::p.xs)*mass u := by rw [load_perm p.perm]; simp only [load_cons]; ring
    _ ≤ D*(mass p.b + mass u) := by
      rw [mul_add]; exact add_le_add (mul_le_mul_of_nonneg_right hx (mass_pos _).le) (mul_le_mul_of_nonneg_right hy (mass_pos _).le)
    _ ≤ _ := hg.trans_eq (by unfold D distance den; ring)

end Cut
end Rapid
end Hilbert16.Transfer.Cluster

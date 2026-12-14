module

public import Hilbert16.Transfer.Clusters.Simplex
public import Mathlib.Data.List.Perm.Subperm

@[expose] public section

/-! A uniform factorial bound without separating any colliding charges.
Delete a pair with large gap if one charge is small. Otherwise all
charges pay for the simplex volume on the logarithmic cone. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}

def margin (A : ℝ) := max 1 (4/A)

structure Cone (c z : ℂ) (A T : ℝ) (l : List Charge) : Prop where
  pos : 0 < A
  axis : 0 ≤ T
  small : ‖z‖ ≤ margin A*Real.exp (T*A/4)
  angle : ∀ a ∈ l, T*‖value a c‖ ≤ total a c z
  spread : ∀ b k, (b::k).Subperm l → ∃ a ∈ b::k, A*k.length ≤ ‖value a c‖

lemma margin_ge (A : ℝ) : 1 ≤ margin A := le_max_left _ _
lemma margin_pos (A : ℝ) : 0 < margin A := zero_lt_one.trans_le (margin_ge A)

lemma separate (ha : a ∈ l) (hb : b ∈ l) (h : b ≠ a) : ∃ k, l.Perm (a::b::k) := by
  classical
  have he := List.perm_cons_erase ha
  have hu := (List.mem_cons.mp (he.mem_iff.mp hb)).resolve_left h
  exact ⟨_,he.trans ((List.perm_cons_erase hu).cons _)⟩

namespace Cone

variable {A T d : ℝ}
lemma restrict (h : Cone c z A T l) (hk : k.Subperm l) : Cone c z A T k :=
  ⟨h.pos,h.axis,h.small,fun a ha => h.angle a (hk.subset ha),fun _ _ ht => h.spread _ _ (ht.trans hk)⟩

lemma large (h : Cone c z A T (a::l)) (hd : ∀ u ∈ a::l, d ≤ total u c z)
    (hm : ∀ u ∈ a::l, A*l.length/2 ≤ ‖value u c‖) :
    ‖kernel (a::l) (c,z)‖ ≤ Real.exp (-d/2)*margin A^l.length/l.length.factorial := by
  have he (u) (hu : u ∈ a::l) : d/2 + (l.length:ℝ)*(T*A/4) ≤ total u c z := by
    linarith [(mul_le_mul_of_nonneg_left (hm u hu) h.axis).trans (h.angle u hu),hd u hu]
  refine (simplex he).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  calc
    _ ≤ Real.exp (-(d/2+(l.length:ℝ)*(T*A/4)))*(margin A*Real.exp (T*A/4))^l.length := by gcongr; exact h.small
    _ = _ := by
      rw [mul_pow,mul_comm (margin A ^ _),← mul_assoc,← Real.exp_nat_mul,← Real.exp_add]
      congr 2
      ring

lemma separated (hA : 0 < A) (hm : A*((l.length:ℝ)+1)/2 ≤ ‖value b c-value a c‖)
    (h₁ : ‖kernel (a::l) (c,z)‖ ≤ Real.exp (-d/2)*margin A^l.length/l.length.factorial)
    (h₂ : ‖kernel (b::l) (c,z)‖ ≤ Real.exp (-d/2)*margin A^l.length/l.length.factorial) :
    ‖kernel (a::b::l) (c,z)‖ ≤ Real.exp (-d/2)*margin A^(l.length+1)/(l.length+1).factorial := by
  let v := kernel (a::b::l) (c,z)
  let X := Real.exp (-d/2)*margin A^l.length/l.length.factorial
  have hh : A*((l.length:ℝ)+1)/2*‖v‖ ≤ X+X := by
    refine (mul_le_mul_of_nonneg_right hm (norm_nonneg _)).trans ?_
    unfold v
    rw [← norm_mul,delete]
    exact (norm_sub_le _ _).trans (add_le_add h₁ h₂)
  have hi : ‖v‖ ≤ (X+X)/(A*((l.length:ℝ)+1)/2) :=
    (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact hh)
  have hX : 0 ≤ X := (norm_nonneg _).trans h₁
  calc
    _ ≤ (X+X)/(A*((l.length:ℝ)+1)/2) := hi
    _ = (4/A)*(X/((l.length:ℝ)+1)) := by field_simp; ring
    _ ≤ margin A*(X/((l.length:ℝ)+1)) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    _ = _ := by unfold X; rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ,div_div]; ring

theorem factorial (h : Cone c z A T (a::l)) (hd : ∀ u ∈ a::l, d ≤ total u c z) :
    ‖kernel (a::l) (c,z)‖ ≤ Real.exp (-d/2)*margin A^l.length/l.length.factorial := by
  generalize hn : l.length = n
  induction n using Nat.strong_induction_on generalizing a l with
  | h n ih =>
    by_cases he : ∀ u ∈ a::l, A*l.length/2 ≤ ‖value u c‖
    · rw [← hn]; exact h.large hd he
    push Not at he
    obtain ⟨u,hu,hu'⟩ := he
    obtain ⟨v,hv,hv'⟩ := h.spread a l (.refl _)
    have hm : A*l.length/2 ≤ ‖value v c-value u c‖ := by
      linarith [norm_sub_norm_le (value v c) (value u c)]
    have he : v ≠ u := by rintro rfl; linarith [norm_nonneg (value v c)]
    obtain ⟨k,hk⟩ := separate hu hv he
    have hi : l.length = k.length+1 := by simpa using hk.length_eq
    have hc (w) (hw : (w::k).Subperm (a::l)) :
        ‖kernel (w::k) (c,z)‖ ≤ Real.exp (-d/2)*margin A^k.length/k.length.factorial :=
      ih k.length (by omega) (h.restrict hw) (fun x hx => hd _ (hw.subset hx)) rfl
    rw [perm hk,← hn,hi]
    rw [hi,Nat.cast_add,Nat.cast_one] at hm
    exact separated h.pos hm
      (hc u ((List.Sublist.cons_cons u (List.sublist_cons_self v k)).subperm.trans hk.symm.subperm))
      (hc v (List.subperm_cons_self.trans hk.symm.subperm))

end Cone
end Hilbert16.Transfer.Cluster


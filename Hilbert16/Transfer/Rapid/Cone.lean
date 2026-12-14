module

public import Hilbert16.Transfer.Rapid.Selection

@[expose] public section

/-! A form of the cone estimate allowing a lower projection
of the charge modulus. When the fast clock is close to vertical
the slow projection suffices. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type*}
open scoped Classical
namespace Rapid
variable {L : Letters I} {ω : ℝ} {j i m n : ℕ}

structure CostCone (V : Charge → ℝ) (c z : ℂ) (A T : ℝ) (l : List Charge) : Prop where
  pos : 0 < A
  axis : 0 ≤ T
  small : ‖z‖ ≤ margin A*Real.exp (T*A/4)
  angle : ∀ a ∈ l, T*V a ≤ total a c z
  diff : ∀ b ∈ l, ∀ a ∈ l, V b - V a ≤ ‖value b c - value a c‖
  spread : ∀ b k, (b::k).Subperm l → ∃ a ∈ b::k, A*k.length ≤ V a

namespace CostCone
variable {V : Charge → ℝ}

variable {A T d : ℝ}
lemma restrict (h : CostCone V c z A T l) (hk : k.Subperm l) : CostCone V c z A T k :=
  ⟨h.pos,h.axis,h.small,fun a ha => h.angle a (hk.subset ha),
   fun _ hb _ ha => h.diff _ (hk.subset hb) _ (hk.subset ha), fun _ _ ht => h.spread _ _ (ht.trans hk)⟩

lemma large (h : CostCone V c z A T (a::l)) (hd : ∀ u ∈ a::l, d ≤ total u c z)
    (hm : ∀ u ∈ a::l, A*l.length/2 ≤ V u) :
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

theorem factorial (h : CostCone V c z A T (a::l)) (hd : ∀ u ∈ a::l, d ≤ total u c z) :
    ‖kernel (a::l) (c,z)‖ ≤ Real.exp (-d/2)*margin A^l.length/l.length.factorial := by
  generalize hn : l.length = n
  induction n using Nat.strong_induction_on generalizing a l with
  | h n ih =>
    by_cases he : ∀ u ∈ a::l, A*l.length/2 ≤ V u
    · rw [← hn]; exact h.large hd he
    push Not at he
    obtain ⟨u,hu,hu'⟩ := he
    obtain ⟨v,hv,hv'⟩ := h.spread a l (.refl _)
    have hm : A*l.length/2 ≤ ‖value v c-value u c‖ := by
      linarith [h.diff _ hv _ hu]
    have he : v ≠ u := by rintro rfl; linarith [mul_nonneg h.pos.le (Nat.cast_nonneg (α := ℝ) l.length)]
    obtain ⟨k,hk⟩ := separate hu hv he
    have hi : l.length = k.length+1 := by simpa using hk.length_eq
    have hc (w) (hw : (w::k).Subperm (a::l)) :
        ‖kernel (w::k) (c,z)‖ ≤ Real.exp (-d/2)*margin A^k.length/k.length.factorial :=
      ih k.length (by omega) (h.restrict hw) (fun x hx => hd _ (hw.subset hx)) rfl
    rw [perm hk,← hn,hi]
    rw [hi,Nat.cast_add,Nat.cast_one] at hm
    exact Cluster.Cone.separated h.pos hm
      (hc u ((List.Sublist.cons_cons u (List.sublist_cons_self v k)).subperm.trans hk.symm.subperm))
      (hc v (List.subperm_cons_self.trans hk.symm.subperm))

end CostCone
end Rapid
end Hilbert16.Transfer.Cluster



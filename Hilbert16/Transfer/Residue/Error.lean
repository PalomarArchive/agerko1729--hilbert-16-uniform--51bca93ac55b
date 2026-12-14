module

public import Hilbert16.Transfer.Residue.Project

@[expose] public section

/-! A partial decomposition into poles preserves the
elimination identity. Unselected nodes need no separation
if they pay for the requested order. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type*}
open scoped Classical
namespace Residue
variable {u v : Charge} {n : ℕ}
variable {A : ℝ} {G : Cost A}
open Rates (order)

abbrev Node := Charge × ℕ
def basis (s : Node) := List.replicate (s.2+1) s.1
def term (c z : ℂ) (l : List Charge) (s : Node) := part s.1 s.2 c l * kernel (basis s) (c,z)
def error (S : Finset Node) (c z : ℂ) (l : List Charge) := kernel l (c,z) - ∑ s ∈ S, term c z l s

variable {S : Finset Node} {T d : ℝ}

lemma completed (s : Node) (hs : s ∈ S) : error S c z (basis s) = 0 := by
  unfold error
  rw [Finset.sum_eq_single_of_mem s hs]
  · simp [term,basis,Residue.repeated]
  intro v _ hv
  rw [term,basis,Residue.repeated,ite_eq_right (by rintro ⟨h,h'⟩; exact hv (Prod.ext h h')),zero_mul]

lemma omitted (s : Node) (hs : s ∉ S) : error S c z (basis s) = kernel (basis s) (c,z) := by
  unfold error
  rw [Finset.sum_eq_zero,sub_zero]
  intro v hv
  rw [term,basis,Residue.repeated,ite_eq_right (by rintro ⟨h,h'⟩; exact hs (Prod.ext h h' ▸ hv)),zero_mul]

structure Select (G : Cost A) (S : Finset Node) (c z : ℂ) (d : ℝ) (l : List Charge) : Prop where
  safe : ∀ s ∈ S, G.Safe s.1 c l
  all : ∀ s, (basis s).Subperm l → total s.1 c z < d → s ∈ S

lemma Select.mono (h : Select G S c z d l) (hk : k.Subperm l) : Select G S c z d k :=
  ⟨fun _ hv => (h.safe _ hv).mono hk,fun _ hv => h.all _ (hv.trans hk)⟩

lemma Cost.Pair.remove (p : G.Pair u c l) (h : Select G S c z d l) :
    p.den c*error S c z l = error S c z (u::p.tail) - error S c z (p.b::p.tail) := by
  have hk : p.den c*kernel l (c,z) = kernel (u::p.tail) (c,z)-kernel (p.b::p.tail) (c,z) := by
    rw [Cluster.perm p.perm]
    exact Cluster.delete _ _ _ _ _
  have he : p.den c*(∑ s ∈ S, term c z l s) =
      (∑ s ∈ S, term c z (u::p.tail) s) - (∑ s ∈ S, term c z (p.b::p.tail) s) := by
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hv := h.safe s hs
    have ha := hv.reg (p.left.subset List.mem_cons_self)
    have hb := hv.reg (p.right.subset List.mem_cons_self)
    rw [term,Residue.perm p.perm,← mul_assoc,Cost.Pair.den,Residue.delete ha hb,sub_mul]
    rfl
  unfold error
  rw [mul_sub,hk,he]
  ring

lemma bound_kernel (G : Cost A) (h : Cone c z A T l) (hd : ∀ a ∈ l, d ≤ total a c z) :
    ‖kernel l (c,z)‖ ≤ Real.exp (-d/2)*G.norming (order l) := by
  cases l with
  | nil => rw [kernel,Pi.zero_apply,norm_zero]; exact mul_nonneg (Real.exp_pos _).le (G.positive _).le
  | cons a l =>
    have ht := h.factorial hd
    rw [mul_div_assoc] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left (G.base _) (Real.exp_pos _).le)

theorem Select.error_bound (h : Select G S c z d l) (ht : Cone c z A T l) :
    ‖error S c z l‖ ≤ Real.exp (-d/2)*G.norming (order l) := by
  induction l using (measure List.length).wf.induction with
  | h l ih =>
    by_cases hm : ∃ s ∈ S, s.1 ∈ l
    swap
    · unfold error
      rw [Finset.sum_eq_zero,sub_zero]
      · refine bound_kernel G ht fun a ha => le_of_not_gt fun he => ?_
        exact hm ⟨(a,0),h.all (a,0) (List.singleton_sublist.mpr ha).subperm he,ha⟩
      intro s hs
      rw [term,absent (fun h => hm ⟨s,hs,h⟩),zero_mul]
    obtain ⟨s,hs,ha⟩ := hm
    by_cases hm : ∃ b ∈ l, b ≠ s.1
    · let p := ((h.safe _ hs).pair ht.spread ha hm).some
      exact p.bound (ih _ (p.short _) (h.mono p.left) (ht.restrict p.left))
        (ih _ (p.short _) (h.mono p.right) (ht.restrict p.right)) (p.remove h)
    obtain ⟨m,he⟩ := copies ha hm
    change l=basis (s.1,m) at he
    subst l
    by_cases hi : (s.1,m) ∈ S
    · rw [completed _ hi,norm_zero]
      exact mul_nonneg (Real.exp_pos _).le (G.positive _).le
    rw [omitted _ hi]
    refine bound_kernel G ht fun a ha => ?_
    have he : a=s.1 := List.eq_of_mem_replicate ha
    rw [he]
    exact le_of_not_gt fun he => hi (h.all _ (.refl _) he)

end Residue
end Hilbert16.Transfer.Cluster


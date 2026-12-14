module

public import Hilbert16.Transfer.Rapid.Project

@[expose] public section

/-! Selection of finitely many poles, with an exponentially
decaying error and the same state-weighted divisor budget. -/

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

variable {C d M : ℝ} {S : Finset Node}

lemma nonreal (hc : c.im ≠ 0) (a b : Charge) : regular a c b := by
  by_cases he : value b c = value a c
  · have hi := congrArg Complex.im he
    simp [value,Complex.mul_im] at hi
    have hh : b.2=a.2 := hi.resolve_right hc
    have hr := congrArg Complex.re he
    simp [value,hh] at hr
    exact Or.inl (Prod.ext hr.symm hh.symm)
  exact Or.inr he

lemma Cut.remove (p : Cut B N c u l) (hc : c.im ≠ 0) :
    p.den c*error S c z l = error S c z (u::p.xs) - error S c z (p.b::p.xs) := by
  have hk : p.den c*kernel l (c,z) = kernel (u::p.xs) (c,z)-kernel (p.b::p.xs) (c,z) := by
    rw [Cluster.perm p.perm]
    exact Cluster.delete _ _ _ _ _
  have he : p.den c*(∑ s ∈ S, term c z l s) =
      (∑ s ∈ S, term c z (u::p.xs) s) - (∑ s ∈ S, term c z (p.b::p.xs) s) := by
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [term,Residue.perm p.perm,← mul_assoc,Cut.den,Residue.delete (nonreal hc _ _) (nonreal hc _ _),sub_mul]
    rfl
  unfold error
  rw [mul_sub,hk,he]
  ring

structure Selection (B : ℝ) (N : ℕ) (S : Finset Node) (c z : ℂ) (d C : ℝ) (l : List Charge) : Prop where
  pos : 0 ≤ C
  high : 1 ≤ B
  safe : ∀ s ∈ S, Guard B N c s.1 l
  all : ∀ s, (basis s).Subperm l → total s.1 c z < d → s ∈ S
  kernel : ∀ k : List Charge, k.Subperm l → (∀ a ∈ k, d ≤ total a c z) → ‖Cluster.kernel k (c,z)‖*load k ≤ C

lemma Selection.mono (h : Selection B N S c z d C l) (hk : k.Subperm l) : Selection B N S c z d C k :=
  ⟨h.pos,h.high,fun _ hv => (h.safe _ hv).mono hk,fun _ hv => h.all _ (hv.trans hk),fun _ hv => h.kernel _ (hv.trans hk)⟩

lemma Selection.bound (h : Selection B N S c z d C l) (hd : ∀ a ∈ l, d ≤ total a c z) :
    ‖Cluster.kernel l (c,z)‖*load l ≤ C*fee B N l :=
  (h.kernel l (.refl _) hd).trans (le_mul_of_one_le_right h.pos (fee_lower h.high))

theorem Selection.error_bound (h : Selection B N S c z d C l) (hc : c.im ≠ 0) :
    ‖error S c z l‖*load l ≤ C*fee B N l := by
  induction l using (measure List.length).wf.induction with
  | h l ih =>
    by_cases hm : ∃ s ∈ S, s.1 ∈ l
    swap
    · unfold error
      rw [Finset.sum_eq_zero,sub_zero]
      · refine h.bound fun a ha => le_of_not_gt fun he => ?_
        exact hm ⟨(a,0),h.all (a,0) (List.singleton_sublist.mpr ha).subperm he,ha⟩
      intro s hs
      rw [term,absent (fun h => hm ⟨s,hs,h⟩),zero_mul]
    obtain ⟨s,hs,ha⟩ := hm
    by_cases hm : ∃ b ∈ l, b ≠ s.1
    · let p := ((h.safe _ hs).cut ha hm).some
      exact p.bound (ih _ (p.short _) (h.mono p.left)) (ih _ (p.short _) (h.mono p.right)) (p.remove hc)
    obtain ⟨m,he⟩ := copies ha hm
    change l=basis (s.1,m) at he
    subst l
    by_cases hi : (s.1,m) ∈ S
    · rw [completed _ hi,norm_zero,zero_mul]
      exact mul_nonneg h.pos (zero_le_one.trans (fee_lower h.high))
    rw [omitted _ hi]
    refine h.bound fun a ha => ?_
    have he : a=s.1 := List.eq_of_mem_replicate ha
    rw [he]
    exact le_of_not_gt fun he => hi (h.all _ (.refl _) he)

end Rapid
end Hilbert16.Transfer.Cluster

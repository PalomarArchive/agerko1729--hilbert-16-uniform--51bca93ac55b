module

public import Hilbert16.Transfer.Residue.Cost

@[expose] public section

/-! Uniform factorial estimate and holomorphy for one
prescribed principal coefficient. -/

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

namespace Cost.Pair
variable (p : G.Pair u c l)

lemma left : (u::p.tail).Subperm l :=
  (List.Sublist.cons_cons _ (List.sublist_cons_self _ _)).subperm.trans p.perm.symm.subperm

lemma right : (p.b::p.tail).Subperm l := List.subperm_cons_self.trans p.perm.symm.subperm

lemma short (a : Charge) : (a::p.tail).length < l.length := by
  rw [p.perm.length_eq]; simp

def den (d : ℂ) := value p.b d-value u d

lemma nonzero : p.den c ≠ 0 := by
  intro he
  have ht := p.gap
  change 2*((p.tail.length:ℝ)+1) ≤ ‖p.den c‖*_ at ht
  rw [he,norm_zero,zero_mul] at ht
  linarith [Nat.cast_nonneg (α := ℝ) p.tail.length]

lemma bound {f : List Charge → ℂ} {C : ℝ}
    (ha : ‖f (u::p.tail)‖ ≤ C*G.norming p.tail.length)
    (hb : ‖f (p.b::p.tail)‖ ≤ C*G.norming p.tail.length)
    (he : p.den c*f l = f (u::p.tail)-f (p.b::p.tail)) :
    ‖f l‖ ≤ C*G.norming (order l) := by
  have ht : ‖p.den c‖ * ‖f l‖ ≤ 2*(C*G.norming p.tail.length) := by
    rw [← norm_mul,he,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add ha hb)
  have hv := p.gap
  change 2*((p.tail.length:ℝ)+1) ≤ ‖p.den c‖*_ at hv
  have hp : 0 ≤ G.price p.tail.length := by
    unfold price
    have := margin_pos A
    have := G.large
    split_ifs <;> positivity
  rw [show order l = p.tail.length+1 by unfold order; rw [p.perm.length_eq]; rfl,
    G.step,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right ht hp,mul_le_mul_of_nonneg_right hv (norm_nonneg (f l))]

lemma proj {d : ℂ} (h : p.den d ≠ 0) :
    p.den d * part u n d l = part u n d (u::p.tail)-part u n d (p.b::p.tail) := by
  rw [Residue.perm p.perm]
  exact Residue.delete (Or.inl rfl) (Or.inr (sub_ne_zero.mp h)) _ _

lemma analytic (ha : AnalyticAt ℂ (fun d => part u n d (u::p.tail)) c)
    (hb : AnalyticAt ℂ (fun d => part u n d (p.b::p.tail)) c) : AnalyticAt ℂ (fun d => part u n d l) c := by
  have hd : AnalyticAt ℂ p.den c := (analytic_value p.b _).sub (analytic_value u _)
  refine ((ha.sub hb).div hd p.nonzero).congr ?_
  filter_upwards [hd.continuousAt.eventually_ne p.nonzero] with d he
  exact (div_eq_iff he).mpr ((p.proj he).symm.trans (mul_comm _ _))

end Cost.Pair

lemma copies (hu : u ∈ l) (hm : ¬ ∃ b ∈ l, b ≠ u) : ∃ m, l = List.replicate (m+1) u := by
  have ht := List.length_pos_of_ne_nil (List.ne_nil_of_mem hu)
  refine ⟨l.length-1,?_⟩
  rw [Nat.sub_add_cancel ht]
  exact List.eq_replicate_length.mpr (by push Not at hm; exact hm)

def Cost.Enough (G : Cost A) (u : Charge) (c : ℂ) (l : List Charge) :=
  ∀ k, k.Subperm l → u ∈ k → (∃ b ∈ k, b ≠ u) → Nonempty (G.Pair u c k)

lemma Cost.Enough.mono (h : G.Enough u c l) (hk : k.Subperm l) : G.Enough u c k :=
  fun _ ht => h _ (ht.trans hk)

theorem Cost.Enough.project (h : G.Enough u c l) (n : ℕ) :
    AnalyticAt ℂ (fun c => part u n c l) c ∧ ‖part u n c l‖ ≤ n.factorial*G.norming (order l) := by
  induction l using (measure List.length).wf.induction with
  | h l ih =>
    have hp := G.positive (order l)
    by_cases hi : u ∈ l
    swap
    · simp only [absent hi,norm_zero]
      exact ⟨analyticAt_const,by positivity⟩
    by_cases hm : ∃ b ∈ l, b ≠ u
    · let p := (h l (.refl _) hi hm).some
      obtain ⟨ha,ha'⟩ := ih _ (p.short _) (h.mono p.left)
      obtain ⟨hb,hb'⟩ := ih _ (p.short _) (h.mono p.right)
      exact ⟨p.analytic ha hb,p.bound ha' hb' (p.proj p.nonzero)⟩
    obtain ⟨m,rfl⟩ := copies hi hm
    simp only [Residue.repeated,true_and]
    refine ⟨analyticAt_const,?_⟩
    split_ifs with he
    · subst m
      simp only [norm_one,order,List.length_replicate,Nat.add_sub_cancel]
      have ht : 0 < (n.factorial:ℝ) := by positivity
      have hb := mul_le_mul_of_nonneg_left (G.base n) ht.le
      rw [mul_div_cancel₀ _ ht.ne'] at hb
      exact (one_le_pow₀ (margin_ge A)).trans hb
    rw [norm_zero]; positivity

theorem Cost.project (h : G.Safe u c l) (hv : Spread A c l) (n : ℕ) :
    AnalyticAt ℂ (fun c => part u n c l) c ∧ ‖part u n c l‖ ≤ n.factorial*G.norming (order l) :=
  Cost.Enough.project (fun _ hk => (h.mono hk).pair (hv.mono hk)) n

end Residue
end Hilbert16.Transfer.Cluster


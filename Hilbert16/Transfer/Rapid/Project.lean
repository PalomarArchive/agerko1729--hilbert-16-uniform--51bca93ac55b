module

public import Hilbert16.Transfer.Rapid.Cut

@[expose] public section

/-! Projection to a single principal part with the weighted
word bound needed in the rapid regime. -/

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

lemma fee_lower (hb : 1 ≤ B) : 1 ≤ fee B N l := one_le_pow₀ hb
lemma fee_upper (hb : 1 ≤ B) : fee B N l ≤ B^N := pow_le_pow_right₀ hb (min_le_right _ _)

lemma Cut.proj (p : Cut B N c u l) {d : ℂ} (h : p.den d ≠ 0) :
    p.den d * part u n d l = part u n d (u::p.xs)-part u n d (p.b::p.xs) := by
  rw [Residue.perm p.perm]
  exact Residue.delete (Or.inl rfl) (Or.inr (sub_ne_zero.mp h)) _ _

lemma Cut.analytic (p : Cut B N c u l) (ha : AnalyticAt ℂ (fun d => part u n d (u::p.xs)) c)
    (hb : AnalyticAt ℂ (fun d => part u n d (p.b::p.xs)) c) : AnalyticAt ℂ (fun d => part u n d l) c := by
  have hd : AnalyticAt ℂ p.den c := (analytic_value p.b _).sub (analytic_value u _)
  refine ((ha.sub hb).div hd p.ne).congr ?_
  filter_upwards [hd.continuousAt.eventually_ne p.ne] with d he
  exact (div_eq_iff he).mpr ((p.proj he).symm.trans (mul_comm _ _))

lemma Layers.factorial (R : Layers L ω) {w : List I} (hl : l.Subperm (L.costs w)) (hn : l.length=n+1) :
    Rapid.load l ≤ n.factorial * Real.exp (2*L.size w) := by
  refine (R.load hl).trans ?_
  rw [hn,pow_succ,two_mul,Real.exp_add,← mul_assoc]
  have he := Real.pow_div_factorial_le_exp (L.size w:ℝ) (Nat.cast_nonneg _) n
  rw [div_le_iff₀ (by positivity),mul_comm] at he
  exact mul_le_mul he (by linarith [Real.add_one_le_exp (L.size w)]) (Nat.cast_nonneg _) (by positivity)

theorem Guard.project {w : List I} (hg : Guard B N c u l) (R : Layers L ω)
    (hl : l.Subperm (L.costs w)) (n : ℕ) :
    AnalyticAt ℂ (fun d => part u n d l) c ∧
      ‖part u n c l‖*load l ≤ (n.factorial*Real.exp (2*L.size w))*fee B N l := by
  induction l using (measure List.length).wf.induction with
  | h l ih =>
    have hf := fee_lower (N := N) (l := l) hg.high
    by_cases hu : u ∈ l
    swap
    · simp only [absent hu,norm_zero,zero_mul]
      exact ⟨analyticAt_const,by positivity⟩
    by_cases hm : ∃ b ∈ l, b ≠ u
    · let p := (hg.cut hu hm).some
      obtain ⟨ha,ha'⟩ := ih _ (p.short _) (hg.mono p.left) (p.left.trans hl)
      obtain ⟨hb,hb'⟩ := ih _ (p.short _) (hg.mono p.right) (p.right.trans hl)
      exact ⟨p.analytic ha hb,p.bound ha' hb' (p.proj p.ne)⟩
    obtain ⟨m,rfl⟩ := copies hu hm
    simp only [Residue.repeated,true_and]
    refine ⟨analyticAt_const,?_⟩
    split_ifs with he
    · subst m
      rw [norm_one,one_mul]
      exact (R.factorial hl (by simp : _=n+1)).trans (le_mul_of_one_le_right (by positivity) hf)
    rw [norm_zero,zero_mul]; positivity

end Rapid
end Hilbert16.Transfer.Cluster

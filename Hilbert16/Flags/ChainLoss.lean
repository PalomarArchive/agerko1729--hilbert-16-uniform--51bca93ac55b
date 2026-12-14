module

public import Hilbert16.Flags.ResidualLimit

@[expose] public section

/-! Each logarithmic recursion costs at most one factor of
each dependent scale along a path of nonzero coefficients. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Flags Layout Elimination Complexify Box.GermRing
variable {α : Type} (D : System α)

inductive System.Chain (D : System α) : Fin (D.n+1) → List (Fin (D.n+1)) → Prop
  | nil (i) : System.Chain D i []
  | cons {i j s} : D.M.dep j → D.M.coeff j i ≠ 0 → System.Chain D j s → System.Chain D i (j::s)

def System.cost (s : List (Fin (D.n+1))) := (s.map D.logWeight).sum

def System.branch (i : Fin (D.n+1)) (s : List (Fin (D.n+1))) :=
  s = [] ∨ ∃ t,D.Chain i t ∧ s = i::t

def System.changes (c : Fin (D.n+1) → ℝ) (s : List (Fin (D.n+1))) :=
  s = [] ∨ ∃ i,D.M.dep i ∧ c i ≠ 0 ∧ D.branch i s

def System.CoversLoss (c : Fin (D.n+1) → ℝ) (e : Exponent (D.n+1)) :=
  ∀ s,D.changes c s → D.cost s < e

variable {D}

lemma System.Chain.dependent {i s} (h : D.Chain i s) : ∀ j ∈ s,D.M.dep j := by
  induction h with
  | nil => simp
  | cons hj _ _ ih => simpa only [List.forall_mem_cons] using And.intro hj ih

lemma System.Chain.ordered {i s} (h : D.Chain i s) : List.Pairwise (· < ·) (i::s) := by
  induction h with
  | nil => simp
  | cons hj hc _ ih =>
    have hi := (D.M.coeff_le_child hc).trans_lt (D.M.child_lt hj)
    exact List.pairwise_cons.mpr ⟨List.forall_mem_cons.mpr
      ⟨hi,fun k hk => hi.trans ((List.pairwise_cons.mp ih).1 _ hk)⟩,ih⟩

lemma System.changes_dependent {c s} (h : D.changes c s) : ∀ j ∈ s,D.M.dep j := by
  rcases h with rfl|⟨i,hi,_,rfl|⟨t,ht,rfl⟩⟩
  · simp
  · simp
  exact List.forall_mem_cons.mpr ⟨hi,ht.dependent⟩

namespace StateGraph
variable {B : Box} (H : StateGraph D B) (bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ)

def factors (s : List (Fin (D.n+1))) (w : B.X × B.Y) :=
  (s.map (fun i => H.W.Z i.rev w)).prod

structure Weighted (p : List (Fin (D.n+1)) → Prop) (f : B.Scalar) : Prop where
  mem : f ∈ (H.presented bg).ring
  decay : ∀ s,p s → Tendsto (H.factors s * f) B.nearby (𝓝 0)

namespace Weighted
variable {H bg} {f g : B.Scalar} {p q : List (Fin (D.n+1)) → Prop}

lemma mono (h : H.Weighted bg p f) (hq : ∀ s,q s → p s) : H.Weighted bg q f :=
  ⟨h.mem,fun s hs => h.decay s (hq _ hs)⟩

lemma limit (h : H.Weighted bg p f) (hp : p []) : Tendsto f B.nearby (𝓝 0) := by
  have he : H.factors [] = 1 := rfl
  simpa only [he,one_mul] using h.decay [] hp

lemma zero : H.Weighted bg p 0 :=
  ⟨(H.presented bg).ring.zero_mem,fun _ _ => by rw [mul_zero];exact tendsto_const_nhds⟩

lemma congr (h : H.Weighted bg p f) (he : f =ᶠ[B.nearby] g) : H.Weighted bg p g :=
  ⟨(H.presented bg).germ h.mem he,fun s hs => (h.decay s hs).congr' (.mul .rfl he)⟩

lemma add (h : H.Weighted bg p f) (hg : H.Weighted bg p g) : H.Weighted bg p (f+g) := by
  refine ⟨(H.presented bg).ring.add_mem h.mem hg.mem,fun s hs => ?_⟩
  rw [mul_add,← add_zero (0:ℝ)]
  exact (h.decay s hs).add (hg.decay s hs)

lemma mul (h : H.Weighted bg p f) (hg : g ∈ (H.presented bg).ring) {a} (ht : Tendsto g B.nearby (𝓝 a)) :
    H.Weighted bg p (f*g) := by
  refine ⟨(H.presented bg).ring.mul_mem h.mem hg,fun s hs => ?_⟩
  rw [← mul_assoc,← zero_mul a]
  exact (h.decay s hs).mul ht

lemma smul (h : H.Weighted bg p f) (c : ℝ) : H.Weighted bg p (c • f) :=
  (h.mul ((H.presented bg).constants c) tendsto_const_nhds).congr (.of_forall fun _ => mul_comm _ _)

lemma sum {I : Type} {F : I → B.Scalar} (t : Finset I) (h : ∀ i ∈ t,H.Weighted bg p (F i)) :
    H.Weighted bg p (∑ i ∈ t,F i) := by
  classical
  induction t using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact zero
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun _ hu => h _ (Finset.mem_insert_of_mem hu))

lemma exp (h : H.Weighted bg p f) (hh : H.Linked bg) (hp : p []) :
    H.Weighted bg p (fun w => Real.exp (f w)-1) := by
  let u : (Unit → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ()
  refine ⟨hh.probe.operates (F := fun w _ => f w) (b := fun _ => 0) (s := fun v => Real.exp (u v)-1)
    (fun _ => h.mem) (tendsto_pi_nhds.mpr fun _ => h.limit hp) ((u.analyticAt _).rexp.sub analyticAt_const),?_⟩
  intro s hs
  have ht := (h.decay s hs).norm.const_mul 2
  rw [norm_zero,mul_zero] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [((h.limit hp).norm.eventually_le_const (by simp : ‖(0:ℝ)‖ < 1))] with w hw
  have he : ‖Real.exp (f w) - 1‖ ≤ 2*‖f w‖ := by
    have hv := Complex.norm_exp_sub_one_le (x := (f w : ℂ)) (by simpa using hw)
    simpa only [← Complex.ofReal_exp,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real] using hv
  rw [Pi.mul_apply,Pi.mul_apply,norm_mul,norm_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left he (norm_nonneg _)

lemma scale {i} (h : H.Weighted bg (D.branch i) f) (hh : H.Linked bg) (hi : D.M.dep i) :
    H.Weighted bg (D.Chain i) (H.W.Z i.rev * f) := by
  refine ⟨(H.presented bg).ring.mul_mem (hh.dependent_value hi) h.mem,fun s hs => ?_⟩
  have he : H.factors (i::s) = H.W.Z i.rev * H.factors s := rfl
  rw [← mul_assoc,mul_comm (H.factors s),← he]
  exact h.decay (i::s) (.inr ⟨s,hs,rfl⟩)

end Weighted
end StateGraph
end Hilbert16.Insertion

module

public import Hilbert16.Flags.GeneratedLimit

@[expose] public section

/-!
# The algebra of convergent functions on a real flag

Local equality is required on open neighborhoods of the
eventual chart points. Thus derivative recipes and identities
of zero sets refer to the same representatives.
-/

noncomputable section
open Function Set Filter Metric Topology
namespace Hilbert16.Elimination
open Flags Flags.Generated

def Box.nearby (B : Box) := B.ranges.bind 𝓝

theorem Box.ranges_le_nearby (B : Box) : B.ranges ≤ B.nearby :=
  fun _ h => (eventually_bind.mp h).mono fun _ he => he.self_of_nhds

namespace Scales
variable {B : Box} {n : ℕ} (D : Scales B n)

def Regular (f : B.Scalar) : Prop :=
  ∃ (P I : Type) (_ : Fintype P) (_ : Fintype I)
    (A : Generators n P I) (F : P → Space B.Y I ℝ → ℝ),
    (∀ p, AnalyticAt ℝ (F p) (B.b,0)) ∧ D.generated A F =ᶠ[B.nearby] f

variable {P I : Type} [Fintype P] [Fintype I]

theorem regular_generated (A : Generators n P I) {F : P → Space B.Y I ℝ → ℝ}
    (h : ∀ p, AnalyticAt ℝ (F p) (B.b,0)) : D.Regular (D.generated A F) :=
  ⟨P,I,inferInstance,inferInstance,A,F,h,.rfl⟩

theorem Regular.congr {D : Scales B n} {f g : B.Scalar}
    (h : D.Regular f) (he : f =ᶠ[B.nearby] g) : D.Regular g := by
  obtain ⟨P,I,hP,hI,A,F,hF,hf⟩ := h
  exact ⟨P,I,hP,hI,A,F,hF,hf.trans he⟩

def args (s : I → Exponent n) (q : B.X × B.Y) : Space B.Y I ℝ :=
  (q.2,fun i => D.monomial (s i) q)

theorem regular_term (d : Exponent n) {s : I → Exponent n} (hs : ∀ i, 0 < s i)
    {f : Space B.Y I ℝ → ℝ} (hf : AnalyticAt ℝ f (B.b,0)) :
    D.Regular (D.monomial d * (f ∘ D.args s)) := by
  let A : Generators n Unit I := ⟨fun _ => d,s,hs⟩
  refine (D.regular_generated A (fun _ => hf)).congr (.of_forall fun q => ?_)
  change (∑ _ : Unit, D.monomial d q * f (D.args s q)) = _
  simp

theorem regular_comp {s : I → Exponent n} (hs : ∀ i, 0 < s i)
    {f : Space B.Y I ℝ → ℝ} (hf : AnalyticAt ℝ f (B.b,0)) :
    D.Regular (f ∘ D.args s) := by
  simpa using D.regular_term 0 hs hf

theorem regular_ordinary {f : B.Y → ℝ} (hf : AnalyticAt ℝ f B.b) :
    D.Regular (fun q => f q.2) :=
  D.regular_comp (s := Empty.elim) (fun i => i.elim) (f := f ∘ Prod.fst)
    (hf.comp analyticAt_fst)

theorem regular_const (c : ℝ) : D.Regular (fun _ => c) :=
  D.regular_ordinary (f := fun _ => c) analyticAt_const

theorem regular_monomial (d : Exponent n) : D.Regular (D.monomial d) := by
  have h := D.regular_term d (s := Empty.elim) (fun i => i.elim) (f := fun _ => 1) analyticAt_const
  exact h.congr (.of_forall fun _ => mul_one _)

def restrict {J : Type} (e : I → J) (q : Space B.Y J ℝ) : Space B.Y I ℝ :=
  (q.1,q.2 ∘ e)

theorem analytic_restrict {J : Type} [Fintype J] (e : I → J) :
    AnalyticAt ℝ (restrict (B := B) e) (B.b,0) :=
  analyticAt_fst.prod (AnalyticAt.pi fun i =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => ℝ) (e i)).analyticAt _).comp analyticAt_snd)

theorem restricted {J : Type} [Fintype J] (e : I → J) {F : Space B.Y I ℝ → ℝ}
    (h : AnalyticAt ℝ F (B.b,0)) : AnalyticAt ℝ (F ∘ restrict e) (B.b,0) :=
  h.comp_of_eq (analytic_restrict e) rfl

variable {D} {f g : B.Scalar}

theorem Regular.add (hf : D.Regular f) (hg : D.Regular g) : D.Regular (f+g) := by
  obtain ⟨P,I,hP,hI,A,F,hF,hf⟩ := hf
  obtain ⟨Q,J,hQ,hJ,U,G,hG,hg⟩ := hg
  let T : Generators n (P ⊕ Q) (I ⊕ J) := ⟨Sum.elim A.shift U.shift,
    Sum.elim A.step U.step,by rintro (i|j); exacts [A.pos i,U.pos j]⟩
  let H : P ⊕ Q → Space B.Y (I ⊕ J) ℝ → ℝ :=
    Sum.elim (fun p => F p ∘ restrict Sum.inl) (fun q => G q ∘ restrict Sum.inr)
  have ha : ∀ p, AnalyticAt ℝ (H p) (B.b,0) := by
    rintro (p | q)
    · exact restricted Sum.inl (hF p)
    exact restricted Sum.inr (hG q)
  have he : D.generated T H = D.generated A F + D.generated U G := by
    ext x
    unfold generated Generators.read
    rw [Fintype.sum_sum_type]
    rfl
  exact (D.regular_generated T ha).congr (he.symm ▸ hf.add hg)

theorem Regular.mul (hf : D.Regular f) (hg : D.Regular g) : D.Regular (f*g) := by
  obtain ⟨P,I,hP,hI,A,F,hF,hf⟩ := hf
  obtain ⟨Q,J,hQ,hJ,U,G,hG,hg⟩ := hg
  let T : Generators n (P × Q) (I ⊕ J) := ⟨fun r => A.shift r.1 + U.shift r.2,
    Sum.elim A.step U.step,by rintro (i|j); exacts [A.pos i,U.pos j]⟩
  let H : P × Q → Space B.Y (I ⊕ J) ℝ → ℝ :=
    fun r => (F r.1 ∘ restrict Sum.inl) * (G r.2 ∘ restrict Sum.inr)
  have ha (r) : AnalyticAt ℝ (H r) (B.b,0) :=
    (restricted Sum.inl (hF r.1)).mul (restricted Sum.inr (hG r.2))
  have he : D.generated T H = D.generated A F * D.generated U G := by
    ext x
    simp only [generated,Pi.mul_apply,Generators.read,Fintype.sum_prod_type,Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    change D.monomial (A.shift p + U.shift q) x * (F p (D.args A.step x) * G q (D.args U.step x)) =
      (D.monomial (A.shift p) x * F p (D.args A.step x)) * (D.monomial (U.shift q) x * G q (D.args U.step x))
    rw [D.add,Pi.mul_apply]
    ring
  exact (D.regular_generated T ha).congr (he.symm ▸ hf.mul hg)

theorem Regular.smul (hf : D.Regular f) (c : ℝ) : D.Regular (c • f) :=
  (D.regular_const c).mul hf

theorem Regular.neg (hf : D.Regular f) : D.Regular (-f) := by
  simpa using hf.smul (-1)

theorem Regular.sub (hf : D.Regular f) (hg : D.Regular g) : D.Regular (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem Regular.sum {J : Type*} {F : J → B.Scalar} (s : Finset J)
    (h : ∀ i ∈ s, D.Regular (F i)) : D.Regular (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction with
  | empty => exact D.regular_const 0
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem Regular.normalize (hf : D.Regular f) (a : Exponent n) : D.Regular (D.normalize a f) := by
  refine ((D.regular_monomial (-a)).mul hf).congr (.of_forall fun q => ?_)
  simp [Scales.normalize,monomial,charge_neg,Real.exp_neg,div_eq_inv_mul]

end Scales
end Hilbert16.Elimination

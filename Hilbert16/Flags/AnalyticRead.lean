module

public import Hilbert16.Flags.RegularLayout

@[expose] public section

/-!
# Analytic functions of finitely many small flag monomials

In this representation there are no exterior powers. Several
expressions can be put on the same ordinary product and then
substituted into any analytic germ at their limiting values.
-/

noncomputable section
open Filter Function Set Topology
open scoped Classical
namespace Hilbert16.Elimination
open Flags Flags.Generated
variable {B : Box} {n : ℕ}

theorem Box.BoundedValues.sub {f g : B.Scalar} (hf : B.BoundedValues f) (hg : B.BoundedValues g) :
    B.BoundedValues (f-g) := by
  filter_upwards [hf,hg] with y hf hg
  obtain ⟨M,hM⟩ := hf
  obtain ⟨N,hN⟩ := hg
  exact ⟨M+N,(hM.and hN).mono fun _ h => (norm_sub_le _ _).trans (add_le_add h.1 h.2)⟩

theorem Box.BoundedValues.congr {f g : B.Scalar} (hf : B.BoundedValues f) (he : f =ᶠ[B.ranges] g) :
    B.BoundedValues g := by
  filter_upwards [hf,ordinary_near he] with y hf he
  obtain ⟨M,hM⟩ := hf
  refine ⟨M,?_⟩
  filter_upwards [hM,(B.hx.prodMk tendsto_const_nhds).eventually he] with i hi hu
  rwa [← hu]

theorem Box.bounded_of_limit {f : B.Scalar} {c : ℝ} (h : Tendsto f B.ranges (𝓝 c)) :
    B.BoundedValues f := by
  have hb := h.norm.eventually (eventually_le_nhds (lt_add_one ‖c‖))
  exact (ordinary_near hb).mono fun _ he => ⟨‖c‖+1,(B.hx.prodMk tendsto_const_nhds).eventually he⟩

namespace Scales
variable (D : Scales B n)
  {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

def AnalyticRead (f : B.X × B.Y → E) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (s : I → Exponent n) (F : Space B.Y I ℝ → E),
    (∀ i, 0 < s i) ∧ AnalyticAt ℝ F (B.b,0) ∧ F ∘ D.args s =ᶠ[B.nearby] f

theorem read_args {I : Type} [Fintype I] {s : I → Exponent n} (hs : ∀ i, 0 < s i)
    {F : Space B.Y I ℝ → E} (hf : AnalyticAt ℝ F (B.b,0)) : D.AnalyticRead (F ∘ D.args s) :=
  ⟨I,inferInstance,s,F,hs,hf,.rfl⟩

theorem read_const (c : E) : D.AnalyticRead (fun _ => c) :=
  D.read_args (s := Empty.elim) (fun i => i.elim) (F := fun _ => c) analyticAt_const

theorem read_ordinary {f : B.Y → E} (hf : AnalyticAt ℝ f B.b) :
    D.AnalyticRead (fun q => f q.2) :=
  D.read_args (s := Empty.elim) (fun i => i.elim) (F := f ∘ Prod.fst) (hf.comp analyticAt_fst)

theorem read_monomial {a : Exponent n} (ha : 0 ≤ a) : D.AnalyticRead (D.monomial a) := by
  rcases ha.eq_or_lt with rfl | hp
  · rw [one]; exact D.read_const 1
  exact D.read_args (s := fun _ : Unit => a) (fun _ => hp) (F := fun z => z.2 ())
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit => ℝ) ()).analyticAt _).comp analyticAt_snd)

namespace AnalyticRead
variable {D} {f g : B.X × B.Y → E} {u : B.X × B.Y → V}

theorem congr (h : D.AnalyticRead f) (he : f =ᶠ[B.nearby] g) : D.AnalyticRead g := by
  obtain ⟨I,hI,s,F,hs,hf,h⟩ := h
  exact ⟨I,hI,s,F,hs,hf,h.trans he⟩

theorem regular {f : B.Scalar} (h : D.AnalyticRead f) : D.Regular f := by
  obtain ⟨I,hI,s,F,hs,hf,h⟩ := h
  exact (D.regular_comp hs hf).congr h

theorem limit (h : D.AnalyticRead f) (hD : D.Analytic) : ∃ c, Tendsto f B.nearby (𝓝 c) := by
  obtain ⟨I,hI,s,F,hs,hf,h⟩ := h
  exact ⟨_,(hf.continuousAt.tendsto.comp (D.args_limit hD hs)).congr' h⟩

theorem bounded {f : B.Scalar} (h : D.AnalyticRead f) (hD : D.Analytic) : B.BoundedValues f := by
  obtain ⟨c,hc⟩ := h.limit hD
  exact Box.bounded_of_limit (hc.mono_left B.ranges_le_nearby)

theorem map (h : D.AnalyticRead f) {p : E → V} (hp : ∀ x, AnalyticAt ℝ p x) :
    D.AnalyticRead (p ∘ f) := by
  obtain ⟨I,hI,s,F,hs,hf,he⟩ := h
  exact (D.read_args hs ((hp _).comp hf)).congr (he.mono fun _ h => congrArg p h)

theorem prod (hf : D.AnalyticRead f) (hu : D.AnalyticRead u) :
    D.AnalyticRead (fun q => (f q,u q)) := by
  obtain ⟨I,hI,s,F,hs,hF,hf⟩ := hf
  obtain ⟨J,hJ,t,G,ht,hG,hu⟩ := hu
  let r := Sum.elim s t
  have hr : ∀ i, 0 < r i := by rintro (i|j); exacts [hs i,ht j]
  have h₁ := hF.comp_of_eq (analytic_restrict (B := B) (Sum.inl : I → I ⊕ J)) rfl
  have h₂ := hG.comp_of_eq (analytic_restrict (B := B) (Sum.inr : J → I ⊕ J)) rfl
  exact (D.read_args hr (h₁.prod h₂)).congr ((hf.and hu).mono fun _ h => Prod.ext h.1 h.2)

theorem add (hf : D.AnalyticRead f) (hg : D.AnalyticRead g) : D.AnalyticRead (f+g) :=
  (hf.prod hg).map (p := fun q => q.1 + q.2) (fun _ => analyticAt_fst.add analyticAt_snd)

theorem mul {f g : B.Scalar} (hf : D.AnalyticRead f) (hg : D.AnalyticRead g) :
    D.AnalyticRead (f*g) :=
  (hf.prod hg).map (p := fun q => q.1 * q.2) (fun _ => analyticAt_fst.mul analyticAt_snd)

theorem sum {J : Type*} (s : Finset J) {f : J → B.X × B.Y → E}
    (h : ∀ j ∈ s, D.AnalyticRead (f j)) : D.AnalyticRead (∑ j ∈ s, f j) := by
  induction s using Finset.induction with
  | empty => exact D.read_const 0
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem of_nonneg {P I : Type} [Fintype P] [Fintype I] (A : Generators n P I)
    {F : P → Space B.Y I ℝ → ℝ} (hf : ∀ p, AnalyticAt ℝ (F p) (B.b,0)) (ha : ∀ p, 0 ≤ A.shift p) :
    D.AnalyticRead (D.generated A F) := by
  rw [generated_eq_sum]
  exact sum _ fun p _ => (D.read_monomial (ha p)).mul (D.read_args A.pos (hf p))

theorem comp (h : D.AnalyticRead f) (hD : D.Analytic) {c : E} (ht : Tendsto f B.ranges (𝓝 c))
    {p : E → V} (hp : AnalyticAt ℝ p c) : D.AnalyticRead (p ∘ f) := by
  obtain ⟨I,hI,s,F,hs,hf,he⟩ := h
  have hh := (hf.continuousAt.tendsto.comp (D.args_limit hD hs)).congr' he
  have he' : F (B.b,0) = c := tendsto_nhds_unique
    ((hh.mono_left B.ranges_le_nearby).comp B.hits) (ht.comp B.hits)
  exact (D.read_args hs (hp.comp_of_eq hf he')).congr (he.mono fun _ h => congrArg p h)

end AnalyticRead
end Scales
end Hilbert16.Elimination

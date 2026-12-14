module

public import Hilbert16.Interior.BaseAlgebraic

@[expose] public section

/-!
# Simultaneous finite preparation on a scalar base (§12.4)

For any fixed finite list of polynomial relations the conclusion
covers all choices of roots, including multiple roots. Exceptional
base coordinates and the number of formulas are uniform in the
parameter. The multiplier is normalized at the center of its
independent argument box. The physical arguments stay strictly
inside that box.
-/

noncomputable section
open Set Filter Metric
open scoped Topology
namespace Hilbert16.Interior.Base

variable {α X ι : Type} [Fintype ι]

structure Chart (α ι : Type) [Fintype ι] (ε : ℝ) where
  index : Type
  [count : Fintype index]
  input : index → Term α
  lead : ι → Term α
  shape : (index → ℂ) → ι → ℂ
  center : index → ℂ
  radius : ℝ
  pos : 0 < radius
  normalized : shape center = 1
  analytic : AnalyticOnNhd ℝ shape (closedBall center radius)
  margin : ∀ y ∈ closedBall center radius, ∀ i, ‖shape y i-1‖ < ε

attribute [instance] Chart.count
variable {ε : ℝ}

def Chart.args (A : Chart α ι ε) (p : α) (r τ : ℝ) (j : A.index) :=
  (A.input j).eval p r τ

def Chart.fits (A : Chart α ι ε) (p : α) (x r : ℝ) (z : ι → ℂ) :=
  let τ := |x-r|
  let y := A.args p r τ
  y ∈ ball A.center (A.radius/2) ∧ ∀ i, z i = (A.lead i).eval p r τ * A.shape y i

theorem simultaneous (F : Setting α X) (z : X → ι → ℂ) (he : 0 < ε)
    (hz : ∀ i, Form F (fun x => z x i)) :
    ∃ A : Chart α ι ε, ∀ᶠ x in F.filter, A.fits (F.parameter x) (F.variableAt x) (F.reference x) (z x) := by
  unfold Form at hz
  choose t f b hf hb hx using hz
  let v := fun x i => f i x / b i
  let s (i : ι) : Term α := ⟨fun p r => (t i).coefficient p r * b i,(t i).weight⟩
  have hv (i) : Germ F (fun x => v x i) 1 := by
    simpa [v,div_eq_mul_inv,hb i] using (hf i).mul (Germ.const F (b i)⁻¹)
  obtain ⟨κ,inst,u,q,g,ht,hg,hn,hv⟩ := Germ.pi (z := v) (w := 1) hv
  have ha : ∀ᶠ y in 𝓝 q, AnalyticAt ℝ g y ∧ ∀ i, ‖g y i-1‖ < ε := by
    refine hg.eventually_analyticAt.and (eventually_all.mpr fun i => ?_)
    have hc := ((continuous_apply i).continuousAt.comp hg.continuousAt).tendsto
    have h : ∀ᶠ a in 𝓝 (g q i), ‖a-1‖ < ε := by
      rw [hn]
      simpa only [Pi.one_apply,← dist_eq_norm] using (show ∀ᶠ a in 𝓝 (1:ℂ), dist a 1 < ε from ball_mem_nhds (1:ℂ) he)
    exact hc.eventually h
  obtain ⟨δ,hd,hδ⟩ := Metric.mem_nhds_iff.mp ha
  have hD (y) (hy : y ∈ closedBall q (δ/2)) := hδ (closedBall_subset_ball (half_lt_self hd) hy)
  let A : Chart α ι ε := ⟨κ,u,s,g,q,δ/2,half_pos hd,hn,fun y h => (hD y h).1,fun y h => (hD y h).2⟩
  refine ⟨A,?_⟩
  filter_upwards [ht.eventually (ball_mem_nhds q (half_pos (half_pos hd))),hv,eventually_all.mpr hx]
    with x hy hv hx
  refine ⟨hy,fun i => ?_⟩
  change z x i = value F (s i) x * g (profile F u x) i
  rw [← hv,hx i]
  simp only [s,v,value,Term.eval]
  field_simp [hb i]

/-- Compactness for pointwise conditions with an arbitrary index set. -/
theorem finite_tests {τ : Type*} (test : τ → X → Prop)
    (h : ∀ F : Ultrafilter X, ∃ i, ∀ᶠ x in F, test i x) :
    ∃ I : Finset τ, ∀ x, ∃ i ∈ I, test i x := by
  classical
  by_contra! hn
  choose x hx using hn
  obtain ⟨U,hU⟩ := exists_ultrafilter_le (atTop : Filter (Finset τ))
  obtain ⟨i,hi⟩ := h (U.map x)
  change ∀ᶠ s in U, test i (x s) at hi
  obtain ⟨s,hs,hi⟩ := ((eventually_ge_atTop ({i}:Finset τ)).filter_mono hU |>.and hi).exists
  exact hx s i (hs (Finset.mem_singleton_self _)) hi

def Covered (R : α → ℝ → (ι → ℂ) → Prop) (ε : ℝ) :=
  ∃ C : Finset (α → ℝ), C.Nonempty ∧ ∃ S : Finset (Chart α ι ε),
    ∀ p x r z, R p x z → x ≠ r → (∀ c ∈ C, |x-r| ≤ |x-c p|) → ∃ A ∈ S, A.fits p x r z

theorem covered (R : α → ℝ → (ι → ℂ) → Prop) (he : 0 < ε)
    (h : ∀ {X : Type} (F : Setting α X) (z : X → ι → ℂ),
      (∀ᶠ x in F.filter, R (F.parameter x) (F.variableAt x) (z x)) → ∀ i, Form F (fun x => z x i)) :
    Covered R ε := by
  classical
  let X := {v : α × ℝ × ℝ × (ι → ℂ) // R v.1 v.2.1 v.2.2.2 ∧ v.2.1 ≠ v.2.2.1}
  let p : X → α := fun v => v.val.1
  let x : X → ℝ := fun v => v.val.2.1
  let r : X → ℝ := fun v => v.val.2.2.1
  let z : X → ι → ℂ := fun v => v.val.2.2.2
  let T := (α → ℝ) ⊕ Chart α ι ε
  let test : T → X → Prop := Sum.elim
    (fun c y => ¬ |x y-r y| ≤ |x y-c (p y)|) (fun A y => A.fits (p y) (x y) (r y) (z y))
  have H (U : Ultrafilter X) : ∃ i, ∀ᶠ y in U, test i y := by
    by_cases hn : ∀ c : α → ℝ, ∀ᶠ y in U, |x y-r y| ≤ |x y-c (p y)|
    · let F : Setting α X := ⟨p,x,r,U,.of_forall fun y => y.property.2,hn⟩
      obtain ⟨A,hA⟩ := simultaneous F z he (h F z (.of_forall fun y => y.property.1))
      exact ⟨.inr A,hA⟩
    obtain ⟨c,hc⟩ := not_forall.mp hn
    exact ⟨.inl c,Ultrafilter.eventually_not.mpr hc⟩
  obtain ⟨I,hI⟩ := finite_tests test H
  let C := insert 0 (I.biUnion (Sum.elim (fun c => {c}) (fun _ => ∅)))
  let S := I.biUnion (Sum.elim (fun _ => ∅) (fun A => {A}))
  refine ⟨C,⟨0,Finset.mem_insert_self ..⟩,S,fun a b d v hv hd hc => ?_⟩
  obtain ⟨i,hi,ht⟩ := hI ⟨(a,b,d,v),hv,hd⟩
  cases i with
  | inl c => exact (ht (hc _ (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨.inl c,hi,Finset.mem_singleton_self _⟩)))).elim
  | inr A => exact ⟨A,Finset.mem_biUnion.mpr ⟨.inr A,hi,Finset.mem_singleton_self _⟩,ht⟩

theorem algebraic_preparation (q : ι → Relation α) (he : 0 < ε) :
    Covered (fun p x z => ∀ i, (q i).holds p x (z i)) ε :=
  covered _ he fun F z h i => relation_form F (q i) (fun x => z x i) (h.mono fun _ h => h i)

end Hilbert16.Interior.Base

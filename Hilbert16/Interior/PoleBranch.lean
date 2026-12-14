module

public import Hilbert16.Interior.PoleSlots

@[expose] public section

/-! # Selecting pole branches uniformly on whole open intervals -/

noncomputable section
open Set Filter
open scoped Topology
namespace Hilbert16.Interior.Poles
open Scalar Base

variable {α : Type} {m : ℕ} {I : Set ℝ} {a : ℝ → Coeff m}

theorem Valid.propagate {f : ℝ → Tuple m} {k : Option (Fin (m+1))} {x : ℝ}
    (ha : AnalyticOnNhd ℝ a I) (hf : AnalyticOnNhd ℝ f I)
    (hn : ∀ i x, x ∈ I → ∀ y, y ∈ I → (f x i = 0 ↔ f y i = 0))
    (ho : IsOpen I) (hi : I.OrdConnected) (hx : x ∈ I) (hv : ∃ᶠ y in 𝓝[≠] x, Valid (a y) (f y) k) :
    ∀ y ∈ I, Valid (a y) (f y) k := by
  let b := fun y => (f y).roots
  have hb : AnalyticOnNhd ℝ b I := fun _ h => AnalyticAt.pi fun j => analytic_project (hf _ h) (.root j)
  have hs : AnalyticOnNhd ℝ (fun y => slots (a y) (b y)) I := by
    intro y hy
    refine AnalyticAt.pi fun j => ?_
    cases j with
    | coeff i => exact analytic_project (ha y hy) i
    | root i => exact analytic_project (hb y hy) i
    | jet i j => exact analytic_shift (ha y hy) (analytic_project (hb y hy) i) j
  have he := hf.eqOn_of_preconnected_of_frequently_eq hs hi.isPreconnected hx (hv.mono fun _ h => h.1)
  obtain ⟨v,hv',hv''⟩ := (hv.and_eventually (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hx))).exists
  have he' (j : Fin (m+1)) (y) (hy : y ∈ I) : f y (.coeff j) = a y j := congrFun (he hy) _
  intro y hy
  refine ⟨he hy,?_⟩
  cases k with
  | none =>
    constructor
    · refine funext fun i => (he' i y hy).symm.trans ((hn (.coeff i) _ hv'' _ hy).mp ?_)
      simp [he' i v hv'',hv'.2.1]
    exact funext fun i => (hn (.root i) _ hv'' _ hy).mp (congrFun hv'.2.2 i)
  | some k =>
    have heq : (a v k = 0 ↔ a y k = 0) := by simpa [he' k v hv'',he' k y hy] using hn (.coeff k) _ hv'' _ hy
    refine ⟨heq.not.mp hv'.2.nonzero,fun z => ?_,fun i hi => (hn (.root i) _ hv'' _ hy).mp (hv'.2.pad i hi)⟩
    have h₁ : AnalyticOnNhd ℝ (fun t => poly (a t) z) I := fun _ h => analytic_poly (ha _ h) z
    have h₂ : AnalyticOnNhd ℝ (fun t => a t k*∏ i : Fin k.val, (z-b t (index k i))) I :=
      fun _ h => analytic_product (ha _ h) (hb _ h) z k
    exact h₁.eqOn_of_preconnected_of_frequently_eq h₂ hi.isPreconnected hx
      (hv.mono fun _ h => h.2.factor z) hy

variable {R : α → ℝ → Coeff m → Prop} {ε : ℝ} {L : Library α (Slot m) ε} {p : α}

theorem select (he : ε ≤ 1) (h : L.covers (Relations R)) (ho : IsOpen I) (hi : I.OrdConnected)
    (hn : I.Nonempty) (hs : ∀ x ∈ I, x ∉ L.cuts p)
    (ha : AnalyticOnNhd ℝ a I) (ht : ∀ x ∈ I, R p x (a x)) :
    ∃ i k, I ⊆ (L.label i).region p ∧ ∀ x ∈ I, Valid (a x) ((L.label i).run p x) k := by
  obtain ⟨x,hx⟩ := hn
  have hf : ∃ᶠ y in 𝓝[≠] x, ∃ i k,
      y ∈ I ∧ y ∈ (L.label i).region p ∧ Valid (a y) ((L.label i).run p y) k := by
    apply Eventually.frequently
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hx)] with y hy
    obtain ⟨t,k,hk⟩ := Valid.exists (a y)
    have he : t.coeffs = a y := congrArg Tuple.coeffs hk.1
    obtain ⟨i,hi,rfl⟩ := h p y t (show Relations R p y t from by rw [Relations,he]; exact ⟨ht y hy,k,hk⟩) (hs y hy)
    exact ⟨i,k,hy,hi,hk⟩
  obtain ⟨i,hi'⟩ := frequently_exists.mp hf
  obtain ⟨k,hk⟩ := frequently_exists.mp hi'
  obtain ⟨y,hy,hj,_⟩ := hk.exists
  have hA : I ⊆ (L.label i).region p := fun t ht => (L.splits i p hi hs y hy t ht).mp hj
  refine ⟨i,k,hA,Valid.propagate ha (fun _ h => (L.label i).chart.analytic_branch _ _ _ _ (hA h))
    ?_ ho hi hx (hk.mono fun _ h => h.2.2)⟩
  exact fun j _ hu _ hv => ((L.label i).chart.branch_zero _ _ he _ (hA hu) j).trans
    ((L.label i).chart.branch_zero _ _ he _ (hA hv) j).symm

structure Motion (a b : ℝ → Coeff m) (k : Fin (m+1)) (I : Set ℝ) : Prop where
  analytic : AnalyticOnNhd ℝ b I
  factor : ∀ x ∈ I, ListAt (a x) (b x) k
  jet : ∀ i j x, x ∈ I → ∀ y, y ∈ I → (shift (a x) (b x i) j = 0 ↔ shift (a y) (b y i) j = 0)

theorem branches (h : AlgebraicData R) :
    ∃ n, ∀ p, ∃ S : Finset ℝ, S.card ≤ n ∧
      ∀ (I : Set ℝ) (a : ℝ → Coeff m), IsOpen I → I.OrdConnected → (∀ x ∈ I, x ∉ S) →
        AnalyticOnNhd ℝ a I → (∀ x ∈ I, R p x (a x)) →
        (∀ x ∈ I, a x = 0) ∨ ∃ b k, Motion a b k I := by
  obtain ⟨L,hL⟩ := (AlgebraicData.cover (R := Relations R) (fun {_} F z => h.relations F z) zero_lt_one).library
  refine ⟨L.bound,fun p => ⟨L.cuts p,L.card p,fun I a ho hi hs ha ht => ?_⟩⟩
  by_cases hn : I.Nonempty
  swap
  · exact Or.inl fun x hx => (hn ⟨x,hx⟩).elim
  obtain ⟨i,k,hA,hk⟩ := select le_rfl hL ho hi hn hs ha ht
  cases k with
  | none => exact Or.inl fun _ h => (hk _ h).2.1
  | some k =>
    let A := L.label i
    let b := fun x => Tuple.roots (A.run p x)
    have hh : AnalyticOnNhd ℝ (A.run p) I := fun _ h => A.chart.analytic_branch _ _ _ _ (hA h)
    refine Or.inr ⟨b,k,fun _ h => AnalyticAt.pi (fun i => analytic_project (hh _ h) (.root i)),
      fun _ h => (hk _ h).2,fun i j x hx y hy => ?_⟩
    have hu (x) (hx : x ∈ I) : A.run p x (.jet i j) = shift (a x) (b x i) j :=
      congrFun (hk x hx).1 _
    rw [← hu x hx,← hu y hy]
    exact (A.chart.branch_zero _ _ le_rfl _ (hA hx) _).trans (A.chart.branch_zero _ _ le_rfl _ (hA hy) _).symm

end Hilbert16.Interior.Poles

module

public import Hilbert16.Transfer.Clusters.Scalar

@[expose] public section

/-! Discreteness of the charge heights follows from positivity
on the nonzero members of a finite list of generators. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type*}

def pulses (S : Set Charge) : AddSubmonoid Charge where
  carrier := {a | ∃ w : List Charge, (∀ i ∈ w, i ∈ S) ∧ w.sum = a}
  zero_mem' := ⟨[],by simp,rfl⟩
  add_mem' := by
    rintro _ _ ⟨w,hw,rfl⟩ ⟨u,hu,rfl⟩
    exact ⟨w++u,fun i hi => (List.mem_append.mp hi).elim (hw _) (hu _),List.sum_append⟩

lemma pulses_mem {S : Set Charge} (ha : a ∈ S) : a ∈ pulses S :=
  ⟨[a],by simpa using ha,List.sum_singleton⟩

lemma list_bound {K : ℝ} (w : List Charge)
    (h : ∀ i ∈ w, 1 ≤ K*i.1 ∧ |i.2| ≤ K*i.1) :
    (w.length:ℝ) ≤ K*w.sum.1 ∧ |w.sum.2| ≤ K*w.sum.1 := by
  induction w with
  | nil => simp
  | cons a w ih =>
    obtain ⟨h₁,h₂⟩ := h _ List.mem_cons_self
    obtain ⟨h₃,h₄⟩ := ih (fun i hi => h _ (List.mem_cons_of_mem _ hi))
    simp only [List.length_cons,List.sum_cons,Prod.fst_add,Prod.snd_add,Nat.cast_succ,mul_add]
    exact ⟨by linarith, (abs_add_le _ _).trans (add_le_add h₂ h₄)⟩

lemma exists_rates {A : ℝ} (hA : 0 < A) {S : Set Charge} (hS : S.Finite)
    (hp : ∀ a ∈ S, a ≠ 0 → 0 < a.1) :
    ∃ R : Rates A, ∀ a ∈ S, a ∈ R.S := by
  let V := S \ {0}
  have hV : V.Finite := hS.subset sdiff_subset
  obtain ⟨K,hK⟩ := ((hV.image (fun a => (1+|a.2|)/a.1)).insert 1).bddAbove
  have h₀ := hK (mem_insert _ _)
  have hb {a} (ha : a ∈ V) : 1 ≤ K*a.1 ∧ |a.2| ≤ K*a.1 := by
    have ht := hp a ha.1 ha.2
    have he := (div_le_iff₀ ht).mp (hK (mem_insert_of_mem _ (mem_image_of_mem _ ha)))
    constructor <;> linarith [abs_nonneg a.2]
  refine ⟨⟨pulses V,K,hA,h₀,?_,?_⟩,?_⟩
  · rintro _ ⟨w,hw,rfl⟩
    exact (list_bound w fun i hi => hb (hw _ hi)).2
  · intro H
    obtain ⟨n,hn⟩ := exists_nat_gt (K*H)
    refine ((finite_words hV n).image (fun w => w.sum)).subset ?_
    rintro _ ⟨⟨w,hw,rfl⟩,hh⟩
    have hv := (list_bound w fun i hi => hb (hw _ hi)).1
    have he := hv.trans ((mul_le_mul_of_nonneg_left hh (by linarith)).trans hn.le)
    exact ⟨w,⟨Nat.cast_le.mp he,hw⟩,rfl⟩
  intro a ha
  by_cases h : a = 0
  · subst a; exact (pulses V).zero_mem
  exact pulses_mem ⟨ha,h⟩

theorem Letters.rates [Finite I] (L : Letters I) {A : ℝ} (hA : 0 < A)
    (h₀ : L.damp ≠ 0 → 0 < L.damp.1)
    (h₁ : ∀ i, L.left i ≠ 0 → 0 < (L.left i).1)
    (h₂ : ∀ i, L.right i ≠ 0 → 0 < (L.right i).1) :
    ∃ R : Rates A, L.Generators R.S := by
  have hS := ((finite_range L.left).union (finite_range L.right)).insert L.damp
  obtain ⟨R,hR⟩ := exists_rates hA hS (by
    rintro _ (rfl|⟨i,rfl⟩|⟨i,rfl⟩)
    · exact h₀
    · exact h₁ i
    exact h₂ i)
  exact ⟨R,hR _ (Or.inl rfl),fun i => hR _ (Or.inr (Or.inl ⟨i,rfl⟩)),
    fun i => hR _ (Or.inr (Or.inr ⟨i,rfl⟩))⟩

end Hilbert16.Transfer.Cluster


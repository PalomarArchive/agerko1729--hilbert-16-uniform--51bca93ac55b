module

public import Hilbert16.Interior.LinkDual
public import Hilbert16.Transfer.Residue.Grid

@[expose] public section

/-! # A sheared integer lattice for rational affine rates -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Links.Dual
open Transfer.Cluster
variable {I : Type} [Fintype I]

theorem nonnegative_rates (r : I → ℝ) (h : ∀ i, Bridge.rational (r i)) (hp : ∀ i, 0 ≤ r i) :
    ∃ s > (0:ℝ), ∃ k : I → ℕ, ∀ i, r i = s*k i := by
  let q i := if r i = 0 then 1 else r i
  have hr (i) : Bridge.rational (q i) := by
    by_cases e : r i = 0
    · exact ⟨1,by simp [q,e]⟩
    simpa [q,e] using h i
  have hq (i) : 0 < q i := by
    by_cases e : r i = 0
    · simp [q,e]
    simpa [q,e] using (hp i).lt_of_ne' e
  obtain ⟨s,hs,k,hk⟩ := common q hr hq
  refine ⟨s,hs,fun i => if r i = 0 then 0 else k i,fun i => ?_⟩
  by_cases e : r i = 0
  · simp [e]
  simpa [q,e,mul_comm] using (hk i).2

structure Discrete (a : Charge) : Prop where
  first : Bridge.rational a.1
  second : Bridge.rational a.2
  pos : 0 ≤ a.1
  tail : a.1 = 0 → 0 ≤ a.2

theorem sheared (a : I → Charge) (h : ∀ i, Discrete (a i)) :
    ∃ R : Residue.Grid, ∀ i, a i ∈ R.S := by
  obtain ⟨B,hB⟩ := ((finite_range fun i => -(a i).2/(a i).1).insert 1).bddAbove
  obtain ⟨K,hK⟩ := exists_nat_gt B
  have ho : (1:ℝ) ≤ K := (hB (mem_insert _ _)).trans hK.le
  let b i := (a i).2+(K:ℝ)*(a i).1
  have hp (i) : 0 ≤ b i := by
    rcases (h i).pos.eq_or_lt with hz|hz
    · simpa [b,← hz] using (h i).tail hz.symm
    have ht := (div_le_iff₀ hz).mp ((hB (mem_insert_of_mem _ (mem_range_self i))).trans hK.le)
    unfold b
    linarith
  have hr (i) : Bridge.rational (b i) := by
    obtain ⟨u,hu⟩ := (h i).first
    obtain ⟨v,hv⟩ := (h i).second
    exact ⟨v+K*u,by simp [b,hu,hv]⟩
  let q : I ⊕ I → ℝ := Sum.elim (fun i => (a i).1) b
  obtain ⟨s,hs,k,hk⟩ := nonnegative_rates q
    (by rintro (i|i); exact (h i).first; exact hr i)
    (by rintro (i|i); exact (h i).pos; exact hp i)
  refine ⟨⟨s,K,hs,ho⟩,fun i => ⟨k (.inl i),k (.inr i),Prod.ext (hk (.inl i)) ?_⟩⟩
  change (a i).2 = s*k (.inr i)-(K:ℝ)*(s*k (.inl i))
  rw [← hk,← hk]
  change (a i).2 = b i - (K:ℝ)*(a i).1
  exact (add_sub_cancel_right _ _).symm

variable {P : Profile I}

theorem lattice (h : Discrete P.damp) (hi : ∀ i, Discrete (P.ω i)) :
    ∃ R : Residue.Grid, (letters P 0).Generators R.S := by
  let a : Option I → Charge := fun i => i.elim P.damp P.ω
  obtain ⟨R,hR⟩ := sheared a (by rintro (_|i); exact h; exact hi i)
  have he (u : Charge) : shift 0 u = u := by simp [shift,rate]
  have hs (i) : shift 0 (P.ω i) ∈ R.S := he _ ▸ hR (some i)
  have hd : shift 0 P.damp ∈ R.S := he _ ▸ hR none
  refine ⟨R,hd,?_,?_⟩
  · rintro (_|i)
    · exact R.S.zero_mem
    cases hv : P.left i <;> simp [letters,hv,hs i]
  rintro (_|i)
  · exact R.S.zero_mem
  cases hv : P.left i <;> simp [letters,hv,hs i]

end Hilbert16.Interior.Links.Dual

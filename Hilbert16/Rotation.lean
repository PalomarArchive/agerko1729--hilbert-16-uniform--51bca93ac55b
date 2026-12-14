module

public import Hilbert16.Rotation.Branch

@[expose] public section

/-!
# Hyperbolic realization by rotation (Lemma 3.9)

The two sides of every displacement branch each give one orbit
for a fixed sign of the rotation. At least half of these sides
work for one common sign. Thus the lower bound holds in the
union of the chosen neighbourhoods, even when some of them
contain no surviving orbit.
-/

open Dulac Set Filter Function
open scoped Topology

namespace Hilbert16
namespace Rotation

noncomputable section

private theorem majority {A : Type*} [Fintype A] (sign : A × Bool → Bool) :
    ∃ b, Fintype.card A ≤ (Finset.univ.filter fun i => sign i = b).card := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => sign i = true)
  have he : (Finset.univ.filter fun i => ¬ sign i = true) =
      (Finset.univ.filter fun i => sign i = false) := by ext; simp
  rw [he,Finset.card_univ,Fintype.card_prod,Fintype.card_bool] at h
  by_cases ht : Fintype.card A ≤ (Finset.univ.filter fun i => sign i = true).card
  · exact ⟨true,ht⟩
  exact ⟨false,by omega⟩

/-- Lemma 3.9 for analytic fields, with the rotation parametrized
by its sign and its positive magnitude. -/
theorem aggregate {X : Plane → Plane} (ha : AnalyticOnNhd ℝ X univ)
    (s : Finset (Set Plane)) (N : s → Set Plane)
    (hs : ∀ i : s, IsLimitCycle X i.val ∧ IsOpen (N i) ∧ i.val ⊆ N i)
    (hd : Pairwise (fun i j => Disjoint (N i) (N j))) :
    ∃ b : Bool, ∃ δ > (0:ℝ), ∀ a ∈ Ioo 0 δ, ∃ t : Finset (Set Plane),
      s.card ≤ t.card ∧ ∀ C ∈ t, IsHyperbolicOrbit (rotate X (signed b a)) C ∧ C ⊆ ⋃ i, N i := by
  classical
  choose sign h using fun i => two_sides ha (hs i).1 (hs i).2.1 (hs i).2.2
  let σ := fun z : s × Bool => sign z.1 z.2
  obtain ⟨b,hb⟩ := majority σ
  let v := Finset.univ.filter fun z => σ z = b
  have ht : s.card ≤ v.card := by simpa only [Fintype.card_coe] using hb
  have he : ∀ᶠ a in 𝓝[>] (0:ℝ), ∃ t : Finset (Set Plane), s.card ≤ t.card ∧
      ∀ C ∈ t, IsHyperbolicOrbit (rotate X (signed b a)) C ∧ C ⊆ ⋃ i, N i := by
    filter_upwards [eventually_all.mpr h] with a H
    choose f hfi hf using H
    let F := fun z : s × Bool => f z.1 z.2
    have hi : Injective F := by
      rintro ⟨i,u⟩ ⟨j,w⟩ e
      change f i u = f j w at e
      have hij : i = j := by
        by_contra hn
        obtain ⟨x,hx⟩ := (hf i u).1.1.isConnected.nonempty
        exact Set.disjoint_left.mp (hd hn) ((hf i u).2 hx) ((hf j w).2 (e.subset hx))
      subst j
      exact Prod.ext rfl (hfi i e)
    refine ⟨v.image F,?_,?_⟩
    · rwa [Finset.card_image_of_injective _ hi]
    intro C hC
    obtain ⟨⟨i,w⟩,hw,rfl⟩ := Finset.mem_image.mp hC
    have e : sign i w = b := (Finset.mem_filter.mp hw).2
    refine ⟨?_,(hf i w).2.trans (subset_iUnion N i)⟩
    rw [← e]
    exact (hf i w).1
  obtain ⟨δ,hδ,hδ'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  exact ⟨b,δ,hδ,fun _ hm => hδ' hm⟩

theorem disjoint_neighbourhoods {X : Plane → Plane} (hX : LocallyLipschitz X)
    (s : Finset (Set Plane)) (hs : ∀ C ∈ s, IsPeriodicOrbit X C) :
    ∃ N : s → Set Plane, (∀ i : s, IsOpen (N i) ∧ i.val ⊆ N i) ∧
      Pairwise (fun i j => Disjoint (N i) (N j)) := by
  have hd : Pairwise (fun i j : s => Disjoint (𝓝ˢ i.val) (𝓝ˢ j.val)) := by
    intro i j hn
    have hi := hs i.val i.property
    have hj := hs j.val j.property
    have h : Disjoint i.val j.val := Set.disjoint_left.mpr fun x hx hy =>
      hn (Subtype.ext (hi.eq_of_meet hj hX ⟨x,hx,hy⟩))
    exact (SeparatedNhds.of_isCompact_isCompact_isClosed hi.isCompact hj.isCompact
      hj.isCompact.isClosed h).disjoint_nhdsSet
  exact hd.exists_mem_filter_basis_of_disjoint (fun i : s => hasBasis_nhdsSet i.val)

end
end Rotation

/-- Lemma 3.9 in the form used in §3.5. Inside a given open set,
we can realize at least as many hyperbolic periodic orbits as any
selected finite collection of limit cycles, without raising the degree. -/
theorem realize_hyperbolic {P Q : Poly} {d : ℕ} (hp : P.totalDegree ≤ d) (hq : Q.totalDegree ≤ d)
    {U : Set Plane} (ho : IsOpen U) (s : Finset (Set Plane))
    (hs : ∀ C ∈ s, IsLimitCycle (field P Q) C ∧ C ⊆ U) :
    ∃ P' Q' : Poly, P'.totalDegree ≤ d ∧ Q'.totalDegree ≤ d ∧
      ∃ t : Finset (Set Plane), s.card ≤ t.card ∧ ∀ C ∈ t, IsHyperbolicOrbit (field P' Q') C ∧ C ⊆ U := by
  obtain ⟨N,hN,hd⟩ := Rotation.disjoint_neighbourhoods (contDiff_field P Q).locallyLipschitz
    s (fun C hC => (hs C hC).1.1)
  let M := fun i => N i ∩ U
  have hm (i : s) : IsLimitCycle (field P Q) i.val ∧ IsOpen (M i) ∧ i.val ⊆ M i :=
    ⟨(hs _ i.property).1,(hN i).1.inter ho,subset_inter (hN i).2 (hs _ i.property).2⟩
  have hdis : Pairwise (fun i j => Disjoint (M i) (M j)) :=
    fun _ _ h => (hd h).mono inter_subset_left inter_subset_left
  obtain ⟨b,δ,hδ,h⟩ := Rotation.aggregate (analytic_field P Q) s M hm hdis
  obtain ⟨t,ht,h'⟩ := h (δ/2) ⟨half_pos hδ,half_lt_self hδ⟩
  let μ := Rotation.signed b (δ/2)
  obtain ⟨hu,hv⟩ := Rotation.rotate_degree hp hq μ
  refine ⟨_,_,hu,hv,t,ht,?_⟩
  rw [← Rotation.rotate_polynomial]
  exact fun C hC => ⟨(h' C hC).1,(h' C hC).2.trans (iUnion_subset fun _ => inter_subset_right)⟩

end Hilbert16

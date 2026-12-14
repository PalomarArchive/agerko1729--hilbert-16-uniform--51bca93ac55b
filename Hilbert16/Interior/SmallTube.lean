module

public import Hilbert16.Counting

@[expose] public section

/-!
# Limits of component bounds in compact sets

Distinct components of a compact zero set admit a separation by
disjoint open sets in the ambient space. The same separation works
on all sufficiently small strict sublevels within the compact set.
-/

noncomputable section
open Set Filter Function
open scoped Topology

namespace Hilbert16.SmallTube

variable {X : Type} [TopologicalSpace X] [T2Space X]

theorem separated {Z : Set X} (hZ : IsCompact Z) {x y : Z}
    (h : ConnectedComponents.mk x ≠ ConnectedComponents.mk y) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ Z ⊆ U ∪ V ∧ x.val ∈ U ∧ y.val ∈ V := by
  classical
  have : CompactSpace Z := isCompact_iff_compactSpace.mp hZ
  have hy : y ∉ connectedComponent x := fun he => h (ConnectedComponents.coe_eq_coe'.mpr he).symm
  rw [connectedComponent_eq_iInter_isClopen,mem_iInter] at hy
  push Not at hy
  obtain ⟨⟨S,hS,hx⟩,hy⟩ := hy
  have hd : Disjoint (Subtype.val '' S) (Subtype.val '' Sᶜ) := by
    apply disjoint_left.mpr
    rintro z ⟨a,ha,rfl⟩ ⟨b,hb,he⟩
    exact hb ((Subtype.ext he).symm ▸ ha)
  obtain ⟨U,V,hu,hv,hs,ht,hd⟩ := SeparatedNhds.of_isCompact_isCompact
    (hS.1.isCompact.image continuous_subtype_val)
    (hS.2.isClosed_compl.isCompact.image continuous_subtype_val) hd
  refine ⟨U,V,hu,hv,hd,?_,hs ⟨x,hx,rfl⟩,ht ⟨y,hy,rfl⟩⟩
  intro z hz
  by_cases he : (⟨z,hz⟩ : Z) ∈ S
  · exact Or.inl (hs ⟨⟨z,hz⟩,he,rfl⟩)
  exact Or.inr (ht ⟨⟨z,hz⟩,he,rfl⟩)

theorem stable {K : Set X} (hk : IsCompact K) {f : X → ℝ} (hf : ContinuousOn f K)
    {x y : ↥(K ∩ f ⁻¹' Iic 0)} (h : ConnectedComponents.mk x ≠ ConnectedComponents.mk y) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ S : Set X, S ⊆ K ∩ f ⁻¹' Iio t →
      ∀ a b : S, a.val = x.val → b.val = y.val → ConnectedComponents.mk a ≠ ConnectedComponents.mk b := by
  have hz : IsCompact (K ∩ f ⁻¹' Iic 0) :=
    hk.of_isClosed_subset (hf.preimage_isClosed_of_isClosed hk.isClosed isClosed_Iic) inter_subset_left
  obtain ⟨U,V,hu,hv,hd,hz',hx,hy⟩ := separated hz h
  have ht : ∀ᶠ t in 𝓝 (0 : ℝ), K ∩ f ⁻¹' Iio t ⊆ U ∪ V := by
    by_cases he : (K \ (U ∪ V)).Nonempty
    · obtain ⟨z,hz,hm⟩ := (hk.diff (hu.union hv)).exists_isMinOn he (hf.mono sdiff_subset)
      have hp : 0 < f z := lt_of_not_ge fun h' => hz.2 (hz' ⟨hz.1,h'⟩)
      filter_upwards [eventually_lt_nhds hp] with t ht z' hz''
      by_contra h'
      exact ht.not_ge ((hm ⟨hz''.1,h'⟩).trans hz''.2.le)
    exact Eventually.of_forall fun _ z hz => by_contra fun h' => he ⟨z,hz.1,h'⟩
  filter_upwards [ht] with t ht S hs a b ha hb he
  have hC : IsPreconnected (connectedComponent a) := isPreconnected_connectedComponent
  obtain ⟨c,_,hc,hc'⟩ := hC _ _ (hu.preimage continuous_subtype_val)
    (hv.preimage continuous_subtype_val) (fun w _ => ht (hs w.property))
    ⟨a,mem_connectedComponent,show a.val ∈ U from ha.symm ▸ hx⟩
    ⟨b,ConnectedComponents.coe_eq_coe'.mp he.symm,show b.val ∈ V from hb.symm ▸ hy⟩
  exact disjoint_left.mp hd hc hc'

omit [T2Space X] in
theorem bound {N : ℕ} (h : ∀ {ι : Type} [Fintype ι] (x : ι → X),
    Injective (fun i => ConnectedComponents.mk (x i)) → Fintype.card ι ≤ N) :
    ENat.card (ConnectedComponents X) ≤ N := by
  classical
  let C := ConnectedComponents X
  choose x hx using (ConnectedComponents.surjective_coe : Surjective (ConnectedComponents.mk : X → C))
  have H (s : Finset C) : s.card ≤ N := by
    have hi : Injective (fun z : ↥s => ConnectedComponents.mk (x z.val)) := by
      intro z w he
      exact Subtype.ext ((hx _).symm.trans (he.trans (hx _)))
    simpa only [Fintype.card_coe] using h _ hi
  by_cases hf : (univ : Set C).Finite
  · have : Finite C := finite_univ_iff.mp hf
    let : Fintype C := Fintype.ofFinite C
    rw [ENat.card_eq_coe_fintype_card]
    exact_mod_cast H Finset.univ
  obtain ⟨s,_,hs⟩ := (show (univ : Set C).Infinite from hf).exists_subset_card_eq (N+1)
  have := H s
  omega

end Hilbert16.SmallTube

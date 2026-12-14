module

public import Hilbert16.Insertion.Forward

@[expose] public section

/-!
# The insertion retains full dimension and is locally invertible

Counting gives one rank inequality. Analytic recovery on a
neighbourhood of the independent old inputs and width gives
the other. This argument includes the case of an identically
zero residual along the sequence of hits.
-/

noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Insertion.Addition
open Flags
variable {α : Type} {l : Filter α} [l.NeBot] {k : Filter (α × ℝ)} [k.NeBot]
  {f : Frame α} {g : Frame (α × ℝ)} (h : Addition f g) (hf : f.Valid l) (hg : g.Valid k) {a : α × ℝ}
include h hf hg

theorem at_point (ha : a ∈ active g) (ho : read f '' active f ∈ 𝓝 (read f a.1)) :
    Module.finrank ℝ (Space g) = Module.finrank ℝ (Space f × ℝ) ∧
    read g '' active g ∈ 𝓝 (read g a) ∧ Bijective (fderiv ℝ (h.back hg) (read g a)) := by
  let x := before f a
  let y := read g a
  obtain ⟨u,hu,he⟩ := h.forward_map hf ha
  have hu' : u x = y := he a (h.active_fst ha)
  have ha' := h.admissible hf hg ha ho
  have hi : id =ᶠ[𝓝 x] h.back hg ∘ u := by
    filter_upwards [ha'] with q hq
    obtain ⟨b,hb,rfl⟩ := hq
    exact ((congrArg (h.back hg) (he b (h.active_fst hb))).trans (h.recover hg hb)).symm
  let J := fderiv ℝ u x
  let K := fderiv ℝ (h.back hg) y
  have hh : K.comp J = ContinuousLinearMap.id ℝ (Space f × ℝ) := by
    have hb : HasFDerivAt (h.back hg) K (u x) := by
      rw [hu']
      exact (h.analytic hg _).differentiableAt.hasFDerivAt
    exact ((hb.comp x hu.differentiableAt.hasFDerivAt).congr_of_eventuallyEq hi).unique (hasFDerivAt_id _)
  have hr : LeftInverse K J := DFunLike.congr_fun hh
  have hd := le_antisymm (h.count hg hf) (LinearMap.finrank_le_finrank_of_injective (f := J.toLinearMap) hr.injective)
  have hv : Bijective J := ⟨hr.injective,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd.symm
    (f := J.toLinearMap)).mp hr.injective⟩
  have hk : Bijective K := ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
    (f := K.toLinearMap)).mpr hr.surjective,hr.surjective⟩
  let M := (LinearEquiv.ofBijective J.toLinearMap hv).toContinuousLinearEquiv
  have hm : HasStrictFDerivAt u (M : (Space f × ℝ) →L[ℝ] Space g) x := hu.hasStrictFDerivAt
  refine ⟨hd,?_,hk⟩
  change read g '' active g ∈ 𝓝 y
  rw [← hu',← hm.map_nhds_eq_of_equiv]
  change ∀ᶠ z in 𝓝 x, u z ∈ read g '' active g
  filter_upwards [ha'] with z hz
  obtain ⟨b,hb,rfl⟩ := hz
  exact ⟨b,hb,(he b (h.active_fst hb)).symm⟩

theorem regular (ha : Tendsto Prod.fst k l) (ho : Full f l) :
    Module.finrank ℝ (Space g) = Module.finrank ℝ (Space f × ℝ) ∧ Full g k ∧
      ∀ᶠ a in k, Bijective (fderiv ℝ (h.back hg) (read g a)) := by
  have ht := ((late hg).and (ha.eventually ho)).mono fun a hi => h.at_point hf hg hi.1 hi.2
  obtain ⟨_,hh⟩ := ht.exists
  exact ⟨hh.1,ht.mono fun _ h => h.2.1,ht.mono fun _ h => h.2.2⟩

theorem ordinary_count (ha : Tendsto Prod.fst k l) (ho : Full f l) :
    Module.finrank ℝ (Y g) ≤ Module.finrank ℝ (Y f) + 1 := by
  have hd := (h.regular hf hg ha ho).1
  have he := Finset.card_le_card h.free
  rw [free,Finset.card_map] at he
  simp only [Module.finrank_prod,dim hg,dim hf,Module.finrank_self,hg.coords_card,hf.coords_card] at hd
  simp only [Y,Module.finrank_fintype_fun_eq_card,Fintype.card_coe]
  omega

end Hilbert16.Insertion.Addition

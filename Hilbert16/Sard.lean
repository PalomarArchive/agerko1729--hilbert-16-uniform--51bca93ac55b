module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.LagrangeMultipliers
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Topology.Connected.LocallyConnected

@[expose] public section

/-!
# Regular values for the multiplier equations

Theorem 3.6 uses Sard's theorem on a constrained locus. In a local chart
whose first coordinates are the constraints, the restriction to that locus
is a map between spaces of the same dimension. We apply the equal-dimensional
Sard lemma to this restriction. The tilted system can then be made regular
simultaneously on any countable list of parameter fibres.
-/

open Function Set Filter MeasureTheory
open scoped Topology

namespace Hilbert16

variable {Z G T : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]

/-- Complete a surjection to a linear isomorphism by supplying coordinates on its kernel. -/
theorem exists_chart_extension (d : Z →L[ℝ] G) (hd : Surjective d)
    (hdim : Module.finrank ℝ Z = Module.finrank ℝ (G × T)) :
    ∃ (p : Z →L[ℝ] T) (e : Z ≃L[ℝ] G × T), ↑e = d.prod p := by
  have hk : Module.finrank ℝ d.toLinearMap.ker = Module.finrank ℝ T := by
    have h := d.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hd, finrank_top, hdim, Module.finrank_prod] at h
    exact Nat.add_left_cancel h
  let i := LinearEquiv.ofFinrankEq d.toLinearMap.ker T hk
  obtain ⟨q, hq⟩ := LinearMap.exists_extend i.toLinearMap
  let p := LinearMap.toContinuousLinearMap q
  have hinj : Injective (d.prod p) := by
    refine (injective_iff_map_eq_zero _).2 ?_
    intro x hx
    have dx : d x = 0 := congrArg Prod.fst hx
    have px : p x = 0 := congrArg Prod.snd hx
    let v : d.toLinearMap.ker := ⟨x, dx⟩
    have hix : i v = 0 := (LinearMap.congr_fun hq v).symm.trans px
    exact congrArg Subtype.val (i.map_eq_zero_iff.mp hix)
  have hsurj : Surjective (d.prod p) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
      (f := (d.prod p).toLinearMap)).mp hinj
  let e := (LinearEquiv.ofBijective (d.prod p).toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  exact ⟨p, e, rfl⟩

/-- Locally the constraint together with a linear map has a differentiable inverse. -/
theorem exists_constraint_chart {F : Z → G} {a : Z} (hF : ContDiffAt ℝ 1 F a)
    (hr : Surjective (fderiv ℝ F a))
    (hdim : Module.finrank ℝ Z = Module.finrank ℝ (G × T)) :
    ∃ (p : Z →L[ℝ] T) (g : G × T → Z),
      (∀ᶠ z in 𝓝 a, g (F z, p z) = z) ∧
      (∀ᶠ u in 𝓝 (F a, p a), (F (g u), p (g u)) = u) ∧
      ContDiffAt ℝ 1 g (F a, p a) := by
  obtain ⟨p, e, he⟩ := exists_chart_extension (fderiv ℝ F a) hr hdim
  let f : Z → G × T := fun z => (F z, p z)
  have hf : ContDiffAt ℝ 1 f a := hF.prodMk p.contDiff.contDiffAt
  have hf' : HasFDerivAt f (e : Z →L[ℝ] G × T) a := by
    rw [he]
    exact (hF.differentiableAt one_ne_zero).hasFDerivAt.prodMk p.hasFDerivAt
  let hs := hf.hasStrictFDerivAt' hf' one_ne_zero
  exact ⟨p, hf.localInverse hf' one_ne_zero, hs.eventually_left_inverse,
    hs.eventually_right_inverse, hf.to_localInverse hf' one_ne_zero⟩

omit [FiniteDimensional ℝ Z] [FiniteDimensional ℝ G] [FiniteDimensional ℝ T] in
/-- At a constrained point, a kernel vector of the full derivative gives a
kernel vector for the derivative of the restricted map in local coordinates. -/
private theorem constrained_singular {F : Z → G} {L : Z → T}
    {p : Z →L[ℝ] T} {g : G × T → Z} {z : Z}
    (hF : DifferentiableAt ℝ F z) (hL : DifferentiableAt ℝ L z)
    (hz : F z = 0) (hg : DifferentiableAt ℝ g (F z, p z))
    (hinv : ∀ᶠ y in 𝓝 z, g (F y, p y) = y)
    (hsing : ¬ Injective ((fderiv ℝ F z).prod (fderiv ℝ L z))) :
    let k := fun t => L (g (0, t))
    k (p z) = L z ∧ DifferentiableAt ℝ k (p z) ∧ ¬ Injective (fderiv ℝ k (p z)) := by
  let k := fun t => L (g (0, t))
  have hz' : g (0, p z) = z := by simpa [hz] using hinv.self_of_nhds
  have hinv' : (fderiv ℝ g (F z, p z)).comp ((fderiv ℝ F z).prod p) =
      ContinuousLinearMap.id ℝ Z :=
    ((hg.hasFDerivAt.comp z (hF.hasFDerivAt.prodMk p.hasFDerivAt)).congr_of_eventuallyEq
      (show id =ᶠ[𝓝 z] fun y => g (F y, p y) from hinv.mono fun _ h => h.symm)).unique
        (hasFDerivAt_id z)
  rw [hz] at hg hinv'
  let i := ContinuousLinearMap.inr ℝ G T
  have hk : HasFDerivAt k
      ((fderiv ℝ L z).comp ((fderiv ℝ g (0, p z)).comp i)) (p z) := by
    have hL' : HasFDerivAt L (fderiv ℝ L z) (g (0, p z)) := by
      rw [hz']
      exact hL.hasFDerivAt
    exact hL'.comp (p z) (hg.hasFDerivAt.comp (p z) i.hasFDerivAt)
  refine ⟨congrArg L hz', hk.differentiableAt, fun hi => hsing ?_⟩
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hFv : fderiv ℝ F z v = 0 := congrArg Prod.fst hv
  have hLv : fderiv ℝ L z v = 0 := congrArg Prod.snd hv
  have hv' : fderiv ℝ g (0, p z) (0, p v) = v := by
    simpa [hFv] using DFunLike.congr_fun hinv' v
  have hkv : fderiv ℝ k (p z) (p v) = 0 := by
    rw [hk.fderiv]
    change fderiv ℝ L z (fderiv ℝ g (0, p z) (0, p v)) = 0
    rw [hv', hLv]
  have hpv : p v = 0 := hi (hkv.trans (map_zero _).symm)
  simpa [hpv, ← Prod.zero_eq_mk] using hv'.symm

section Measure

variable [MeasurableSpace T] [BorelSpace T] (μ : Measure T) [μ.IsAddHaarMeasure]

/-- Critical values of a map restricted to the regular level set of another map
have measure zero when the combined map is square. -/
theorem constrained_sard (F : Z → G) (L : Z → T) (s : Set Z)
    (hdim : Module.finrank ℝ Z = Module.finrank ℝ (G × T))
    (hzero : ∀ z ∈ s, F z = 0) (hF : ∀ z ∈ s, ContDiffAt ℝ 1 F z)
    (hr : ∀ z ∈ s, Surjective (fderiv ℝ F z))
    (hL : ∀ z ∈ s, DifferentiableAt ℝ L z)
    (hsing : ∀ z ∈ s, ¬ Injective ((fderiv ℝ F z).prod (fderiv ℝ L z))) :
    μ (L '' s) = 0 := by
  classical
  have local_null : ∀ a, ∃ V ∈ 𝓝 a, a ∈ s → μ (L '' (s ∩ V)) = 0 := by
    intro a
    by_cases ha : a ∈ s
    swap
    · exact ⟨univ, univ_mem, fun h => (ha h).elim⟩
    obtain ⟨p, g, hg, _, hgd⟩ := exists_constraint_chart (hF a ha) (hr a ha) hdim
    let V := {z | (∀ᶠ y in 𝓝 z, g (F y, p y) = y) ∧ DifferentiableAt ℝ g (F z, p z)}
    have hV : V ∈ 𝓝 a := by
      have hp := (hF a ha).continuousAt.prodMk p.continuous.continuousAt
      filter_upwards [eventually_eventually_nhds.mpr hg,
        hp.eventually (hgd.eventually (by simp))] with z hi hd
      exact ⟨hi, hd.differentiableAt one_ne_zero⟩
    refine ⟨V, hV, fun _ => ?_⟩
    let k := fun t => L (g (0, t))
    let S := {t | DifferentiableAt ℝ k t ∧ ¬ Injective (fderiv ℝ k t)}
    have hS : μ (k '' S) = 0 := by
      refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
        (fun t ht => ht.1.hasFDerivAt.hasFDerivWithinAt) (fun t ht => ?_)
      exact LinearMap.det_eq_zero_iff_ker_ne_bot.mpr (mt LinearMap.ker_eq_bot.mp ht.2)
    refine measure_mono_null ?_ hS
    rintro _ ⟨z, ⟨hz, hi, hd⟩, rfl⟩
    obtain ⟨heq, hk⟩ := constrained_singular ((hF z hz).differentiableAt one_ne_zero)
      (hL z hz) (hzero z hz) hd hi (hsing z hz)
    exact ⟨p z, hk, heq⟩
  choose V hV hnull using local_null
  obtain ⟨u, hus, huc, hu⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (s := s) (fun a _ => mem_nhdsWithin_of_mem_nhds (hV a))
  have := huc.to_subtype
  have hsub : L '' s ⊆ ⋃ a : u, L '' (s ∩ V a) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨a, ha, hva⟩ := mem_iUnion₂.mp (hu hz)
    exact mem_iUnion_of_mem (⟨a, ha⟩ : u) ⟨z, ⟨hz, hva⟩, rfl⟩
  exact measure_mono_null hsub (measure_iUnion_null fun a => hnull a (hus a.2))

/-- Almost every tilt makes the combined equations regular at all their solutions. -/
theorem ae_regular_tilt (F : Z → G) (L : Z → T) (U : Set Z)
    (hdim : Module.finrank ℝ Z = Module.finrank ℝ (G × T))
    (hF : ∀ z ∈ U, ContDiffAt ℝ 1 F z)
    (hr : ∀ z ∈ U, F z = 0 → Surjective (fderiv ℝ F z))
    (hL : ∀ z ∈ U, DifferentiableAt ℝ L z) :
    ∀ᵐ t ∂μ, ∀ z ∈ U, F z = 0 → L z = t →
      Bijective (fderiv ℝ (fun w => (F w, L w - t)) z) := by
  let s := {z ∈ U | F z = 0 ∧ ¬ Injective ((fderiv ℝ F z).prod (fderiv ℝ L z))}
  have hs : μ (L '' s) = 0 :=
    constrained_sard μ F L s hdim (fun _ h => h.2.1) (fun z h => hF z h.1)
      (fun z h => hr z h.1 h.2.1) (fun z h => hL z h.1) (fun _ h => h.2.2)
  have hgood : ∀ᵐ t ∂μ, t ∉ L '' s := ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using hs)
  filter_upwards [hgood] with t ht z hz hFz hLz
  have hi : Injective ((fderiv ℝ F z).prod (fderiv ℝ L z)) := by
    by_contra! h
    exact ht ⟨z, ⟨hz, hFz, h⟩, hLz⟩
  rw [(((hF z hz).differentiableAt one_ne_zero).hasFDerivAt.prodMk
    ((hL z hz).hasFDerivAt.sub_const t)).fderiv]
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
    (f := ((fderiv ℝ F z).prod (fderiv ℝ L z)).toLinearMap)).mp hi⟩

end Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem finrank_strongDual :
    Module.finrank ℝ (StrongDual ℝ E) = Module.finrank ℝ E :=
  (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq.symm.trans
    Subspace.dual_finrank_eq

/-- Use a single tilt for countably many fibres in Theorem 3.6, Steps 3 and 6.
The multiplier space and the tilt space are the continuous duals. -/
theorem exists_regular_dual_tilt {ι : Type*} [Countable ι] (F : ι → E → G)
    (L : ι → E × StrongDual ℝ G → StrongDual ℝ E) (U : ι → Set E)
    (hF : ∀ i x, x ∈ U i → ContDiffAt ℝ 1 (F i) x)
    (hr : ∀ i x, x ∈ U i → F i x = 0 → Surjective (fderiv ℝ (F i) x))
    (hL : ∀ i z, z.1 ∈ U i → DifferentiableAt ℝ (L i) z) :
    ∃ t, ∀ i (z : E × StrongDual ℝ G), z.1 ∈ U i → F i z.1 = 0 → L i z = t →
      Bijective (fderiv ℝ (fun w : E × StrongDual ℝ G => (F i w.1, L i w - t)) z) := by
  borelize (StrongDual ℝ E)
  let μ : Measure (StrongDual ℝ E) := Measure.addHaar
  have hd : Module.finrank ℝ (E × StrongDual ℝ G) = Module.finrank ℝ (G × StrongDual ℝ E) := by
    rw [Module.finrank_prod, Module.finrank_prod, finrank_strongDual, finrank_strongDual, add_comm]
  have h : ∀ i, ∀ᵐ t ∂μ, ∀ z : E × StrongDual ℝ G, z.1 ∈ U i → F i z.1 = 0 → L i z = t →
      Bijective (fderiv ℝ (fun w : E × StrongDual ℝ G => (F i w.1, L i w - t)) z) := by
    intro i
    refine ae_regular_tilt μ (F i ∘ Prod.fst) (L i) (Prod.fst ⁻¹' U i) hd
      (fun z hz => (hF i z.1 hz).comp z contDiffAt_fst) ?_ (hL i)
    intro z hz hzero
    rw [(((hF i z.1 hz).differentiableAt one_ne_zero).hasFDerivAt.comp z
      hasFDerivAt_fst).fderiv]
    intro v
    obtain ⟨u, hu⟩ := hr i z.1 hz hzero v
    exact ⟨(u, 0), hu⟩
  exact (ae_all_iff.mpr h).exists

/-- A component minimum on a regular fibre gives a Lagrange multiplier. -/
theorem exists_multiplier_at_component_min {F : E → G} {φ : E → ℝ} {U : Set E}
    [LocallyConnectedSpace ↥{x : E | x ∈ U ∧ F x = 0}]
    (a : ↥{x : E | x ∈ U ∧ F x = 0}) (hU : IsOpen U)
    (hF : ContDiffAt ℝ 1 F a.val) (hr : Surjective (fderiv ℝ F a.val))
    (hφ : ContDiffAt ℝ 1 φ a.val)
    (hm : IsMinOn (fun z : ↥{x : E | x ∈ U ∧ F x = 0} => φ z.val) (connectedComponent a) a) :
    ∃ l : StrongDual ℝ G, l.comp (fderiv ℝ F a.val) = fderiv ℝ φ a.val := by
  have he : IsLocalExtrOn φ {x | F x = F a.val} a.val := by
    left
    obtain ⟨V, hV, heq⟩ := isOpen_induced_iff.mp (isOpen_connectedComponent (x := a))
    have ha : a.val ∈ V := by
      change a ∈ Subtype.val ⁻¹' V
      rw [heq]
      exact mem_connectedComponent
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hV.mem_nhds ha),
      mem_nhdsWithin_of_mem_nhds (hU.mem_nhds a.2.1), self_mem_nhdsWithin] with x hx hxu hfx
    let z : ↥{x : E | x ∈ U ∧ F x = 0} := ⟨x, hxu, hfx.trans a.2.2⟩
    have hz : z ∈ connectedComponent a := by rwa [← heq]
    exact hm hz
  obtain ⟨l, c, hne, hl⟩ := he.exists_linear_map_of_hasStrictFDerivAt
    (hF.hasStrictFDerivAt one_ne_zero) (hφ.hasStrictFDerivAt one_ne_zero)
  have hc : c ≠ 0 := by
    intro h
    have hz : l = 0 := by
      ext y
      obtain ⟨x, rfl⟩ := hr y
      simpa [h] using hl x
    exact hne (by simp [h, hz])
  refine ⟨-c⁻¹ • LinearMap.toContinuousLinearMap l, ?_⟩
  ext x
  change -c⁻¹ * l (fderiv ℝ F a.val x) = fderiv ℝ φ a.val x
  rw [eq_neg_of_add_eq_zero_left (hl x), smul_eq_mul, neg_mul_neg, ← mul_assoc,
    inv_mul_cancel₀ hc, one_mul]

end Hilbert16

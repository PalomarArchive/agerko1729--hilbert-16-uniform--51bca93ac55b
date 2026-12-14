module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Topology.Connected.LocallyConnected

@[expose] public section

/-!
# Freeing one real parameter in a regular square system

For Theorem 3.6, Step 2 we glue local sections over intervals.
Intersections of intervals are preconnected,
so two sections agreeing at one point agree throughout their overlap. Points
reachable on a single section form a clopen set.
-/

open Set Topology Filter

namespace Hilbert16

section Intervals

variable {E : Type*} [TopologicalSpace E] [T2Space E] {f : E → ℝ}

private def OnSameBranch (f : E → ℝ) (x y : E) : Prop :=
  ∃ I : Set ℝ, ∃ g : ℝ → E, IsOpen I ∧ IsPreconnected I ∧ ContinuousOn g I ∧
    (∀ t ∈ I, f (g t) = t) ∧ f x ∈ I ∧ g (f x) = x ∧ f y ∈ I ∧ g (f y) = y

omit [T2Space E] in
private lemma OnSameBranch.symm {x y : E} (h : OnSameBranch f x y) :
    OnSameBranch f y x := by
  obtain ⟨I, g, ho, hc, hg, hi, hx, hx', hy, hy'⟩ := h
  exact ⟨I, g, ho, hc, hg, hi, hy, hy', hx, hx'⟩

private lemma OnSameBranch.trans {x y z : E} (hf : IsLocalHomeomorph f)
    (hxy : OnSameBranch f x y) (hyz : OnSameBranch f y z) : OnSameBranch f x z := by
  classical
  obtain ⟨I, g, hIo, hIc, hg, hfg, hx, hx', hy, hy'⟩ := hxy
  obtain ⟨J, h, hJo, hJc, hh, hfh, hyJ, hyJ', hz, hz'⟩ := hyz
  have he : EqOn g h (I ∩ J) :=
    (T2Space.isSeparatedMap f).eqOn_of_comp_eqOn hf.isLocallyInjective
      (hIc.ordConnected.inter hJc.ordConnected).isPreconnected
      (hg.mono inter_subset_left) (hh.mono inter_subset_right)
      (fun t ht => (hfg t ht.1).trans (hfh t ht.2).symm)
      ⟨hy, hyJ⟩ (hy'.trans hyJ'.symm)
  let k : ℝ → E := fun t => if t ∈ I then g t else h t
  have hkI : EqOn k g I := fun t ht => ite_eq_left ht
  have hkJ : EqOn k h J := by
    intro t ht
    by_cases ht' : t ∈ I
    · exact (hkI ht').trans (he ⟨ht', ht⟩)
    · exact ite_eq_right ht'
  refine ⟨I ∪ J, k, hIo.union hJo, IsPreconnected.union (f y) hy hyJ hIc hJc,
    (hg.congr hkI).union_of_isOpen (hh.congr hkJ) hIo hJo,
    ?_, Or.inl hx, (hkI hx).trans hx', Or.inr hz, (hkJ hz).trans hz'⟩
  rintro t (ht | ht)
  · rw [hkI ht, hfg t ht]
  · rw [hkJ ht, hfh t ht]

omit [T2Space E] in
private lemma eventually_onSameBranch (hf : IsLocalHomeomorph f) (x : E) :
    ∀ᶠ y in 𝓝 x, OnSameBranch f x y := by
  let e := hf.localInverseAt x
  obtain ⟨a, b, hx, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (e.open_source.mem_nhds hf.apply_self_mem_localInverseAt_source)
  have hxe : e (f x) = x := hf.localInverseAt_apply_self
  have hopen := e.isOpen_image_of_subset_source isOpen_Ioo hab
  filter_upwards [hopen.mem_nhds ⟨f x, hx, hxe⟩] with y hy
  obtain ⟨t, ht, rfl⟩ := hy
  have ht' : f (e t) = t := hf.apply_localInverseAt_of_mem (hab ht)
  refine ⟨Ioo a b, e, isOpen_Ioo, isPreconnected_Ioo, e.continuousOn.mono hab,
    fun _ hu => hf.apply_localInverseAt_of_mem (hab hu), hx, hxe, ?_, ?_⟩
  · rwa [ht']
  · rw [ht']

/-- A local homeomorphism from a Hausdorff space to the line is injective on
each connected component. No countability or properness is required. -/
theorem injOn_connectedComponent_of_localHomeomorph (hf : IsLocalHomeomorph f) (x : E) :
    InjOn f (connectedComponent x) := by
  have hc : IsClopen {y | OnSameBranch f x y} := by
    constructor
    · refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr ?_)
      intro y hy
      exact (eventually_onSameBranch hf y).mono fun z hz hxz =>
        hy (OnSameBranch.trans hf hxz hz.symm)
    · refine isOpen_iff_mem_nhds.mpr fun y hy => ?_
      exact (eventually_onSameBranch hf y).mono fun z hz => OnSameBranch.trans hf hy hz
  have hs := hc.connectedComponent_subset (eventually_onSameBranch hf x).self_of_nhds
  intro y hy z hz he
  obtain ⟨I, g, _, _, _, _, _, hy', _, hz'⟩ :=
    OnSameBranch.trans hf (OnSameBranch.symm (hs hy)) (hs hz)
  exact hy'.symm.trans ((congrArg g he).trans hz')

end Intervals

section Regular

variable {P X Y : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- Projection of the regular zero set of a square system to parameter space
is a local homeomorphism. -/
theorem regular_isLocalHomeomorph_fst {U : Set (P × X)} {f : P × X → Y}
    (hU : IsOpen U) (hd : ∀ z ∈ U, ContDiffAt ℝ 1 f z)
    (hi : ∀ z ∈ {z | z ∈ U ∧ f z = 0},
      Function.Bijective (fderiv ℝ (fun x => f (z.1, x)) z.2)) :
    IsLocalHomeomorph (fun z : {z // z ∈ U ∧ f z = 0} => z.val.1) := by
  have := FiniteDimensional.complete ℝ P
  have := FiniteDimensional.complete ℝ X
  have := FiniteDimensional.complete ℝ Y
  let Z := {z | z ∈ U ∧ f z = 0}
  let p : Z → P := fun z => z.val.1
  have dc (z : Z) := (hd z.val z.property.1).hasStrictFDerivAt one_ne_zero
  have inv (z : Z) :
      ((fderiv ℝ f z.val).comp (ContinuousLinearMap.inr ℝ P X)).IsInvertible := by
    let A := fderiv ℝ (fun x => f (z.val.1, x)) z.val.2
    have ha : A = (fderiv ℝ f z.val).comp (ContinuousLinearMap.inr ℝ P X) :=
      ((dc z).hasFDerivAt.comp z.val.2 (hasFDerivAt_prodMk_right z.val.1 z.val.2)).fderiv
    rw [← ha]
    have h := hi z.val z.property
    exact ⟨ContinuousLinearEquiv.ofBijective A
      (LinearMap.ker_eq_bot.mpr h.1) (LinearMap.range_eq_top.mpr h.2), rfl⟩
  let g (z : Z) := (dc z).implicitFunctionOfProdDomain (inv z)
  have hp : Continuous p := continuous_fst.comp continuous_subtype_val
  have ho : IsOpenMap p := by
    refine IsOpenMap.of_nhds_le fun z s hs => ?_
    rw [mem_map, IsInducing.subtypeVal.nhds_eq_comap, mem_comap] at hs
    obtain ⟨V, hV, hVs⟩ := hs
    have hg : Tendsto (fun t => (t, g z t)) (𝓝 (p z)) (𝓝 z.val) :=
      tendsto_id.prodMk_nhds ((dc z).tendsto_implicitFunctionOfProdDomain (inv z))
    filter_upwards [hg hV, hg (hU.mem_nhds z.property.1),
      (dc z).eventually_apply_implicitFunctionOfProdDomain (inv z)] with t ht htu htf
    exact hVs (show (⟨(t, g z t), htu, htf.trans z.property.2⟩ : Z) ∈
      Subtype.val ⁻¹' V from ht)
  have hl : IsLocallyInjective p := by
    refine isLocallyInjective_iff_nhds.mpr fun z => ?_
    have hg : ∀ᶠ w : Z in 𝓝 z, g z (p w) = w.val.2 := by
      filter_upwards [continuous_subtype_val.continuousAt.eventually
        ((dc z).eventually_apply_eq_iff_implicitFunctionOfProdDomain (inv z))] with w hw
      exact hw.mp (w.property.2.trans z.property.2.symm)
    refine ⟨_, hg, fun w hw v hv he => ?_⟩
    exact Subtype.ext (Prod.ext he (hw.symm.trans ((congrArg (g z) he).trans hv)))
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr fun z => ?_
  obtain ⟨V, hV, hz, hj⟩ := hl z
  exact ⟨V, hV.mem_nhds hz, IsOpenEmbedding.of_continuous_injective_isOpenMap
    (hp.comp continuous_subtype_val) (injOn_iff_injective.mp hj) (ho.comp hV.isOpenMap_subtype_val)⟩

/-- The injection underlying inequality (3.4). Two points of a regular
solution curve with the same parameter and the same component coincide. -/
theorem regular_curve_injective {U : Set (ℝ × X)} {f : ℝ × X → Y}
    (hU : IsOpen U) (hd : ∀ z ∈ U, ContDiffAt ℝ 1 f z)
    (hi : ∀ z ∈ {z | z ∈ U ∧ f z = 0},
      Function.Bijective (fderiv ℝ (fun x => f (z.1, x)) z.2))
    (z w : {z // z ∈ U ∧ f z = 0}) (hc : ConnectedComponents.mk z = ConnectedComponents.mk w)
    (he : z.val.1 = w.val.1) : z = w :=
  injOn_connectedComponent_of_localHomeomorph (regular_isLocalHomeomorph_fst hU hd hi) w
    (ConnectedComponents.coe_eq_coe'.mp hc) mem_connectedComponent he

/-- In a regular system, every component of the zero set is open in that set.
Here we prove the local connectedness needed to apply
`isOpen_connectedComponent` also for rectangular systems. -/
theorem regular_locallyConnectedSpace {U : Set X} {f : X → Y}
    (hU : IsOpen U) (hd : ∀ z ∈ U, ContDiffAt ℝ 1 f z)
    (hi : ∀ z ∈ {z | z ∈ U ∧ f z = 0}, Function.Surjective (fderiv ℝ f z)) :
    LocallyConnectedSpace {z // z ∈ U ∧ f z = 0} := by
  have := FiniteDimensional.complete ℝ X
  let Z := {z | z ∈ U ∧ f z = 0}
  change LocallyConnectedSpace Z
  refine locallyConnectedSpace_iff_connected_subsets.mpr fun z W hW => ?_
  rw [IsInducing.subtypeVal.nhds_eq_comap, mem_comap] at hW
  obtain ⟨V, hV, hVW⟩ := hW
  let A := fderiv ℝ f z.val
  let K := A.ker
  have hf := (hd z.val z.property.1).hasStrictFDerivAt one_ne_zero
  have ha : A.range = ⊤ := LinearMap.range_eq_top.mpr (hi z.val z.property)
  let e := hf.implicitToOpenPartialHomeomorph f A ha
  have hzs : z.val ∈ e.source := hf.mem_implicitToOpenPartialHomeomorph_source ha
  have hz : e z.val = (0, 0) := by
    exact (hf.implicitToOpenPartialHomeomorph_self ha).trans
      (congrArg (fun y : Y => (y, (0 : K))) z.property.2)
  have hfst (w : X) : (e w).1 = f w := hf.implicitToOpenPartialHomeomorph_fst ha w
  let i : K → Y × K := fun t => (0, t)
  have hc : Continuous i := continuous_const.prodMk continuous_id
  let g : K → X := e.symm ∘ i
  have ht : Tendsto i (𝓝 0) (𝓝 (e z.val)) := by rw [hz]; exact hc.continuousAt
  have hg : Tendsto g (𝓝 0) (𝓝 z.val) := (e.tendsto_symm hzs).comp ht
  have hn : ∀ᶠ t in 𝓝 (0 : K), i t ∈ e.target ∧ g t ∈ U ∧ g t ∈ V :=
    inter_mem (ht (e.open_target.mem_nhds (e.map_source hzs)))
      (inter_mem (hg (hU.mem_nhds z.property.1)) (hg hV))
  obtain ⟨r, hr, hB⟩ := Metric.mem_nhds_iff.mp hn
  let B := Metric.ball (0 : K) r
  have hgB : ContinuousOn g B := e.symm.continuousOn.comp hc.continuousOn
    (fun _ ht => (hB ht).1)
  have hBZ : g '' B ⊆ Z := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨(hB ht).2.1, ?_⟩
    rw [← hfst]
    exact congrArg Prod.fst (e.right_inv (hB ht).1)
  refine ⟨Subtype.val ⁻¹' (g '' B), ?_, ?_, ?_⟩
  · have hcoord : Tendsto (fun w : Z => (e w.val).2) (𝓝 z) (𝓝 (0 : K)) := by
      have := (e.continuousAt hzs).snd.comp (continuous_subtype_val.continuousAt (x := z))
      simpa only [ContinuousAt, Function.comp_def, hz] using this
    filter_upwards [continuous_subtype_val.continuousAt (e.open_source.mem_nhds hzs),
      hcoord (Metric.ball_mem_nhds _ hr)] with w hw hwb
    refine ⟨(e w.val).2, hwb, ?_⟩
    have heq : i (e w.val).2 = e w.val :=
      Prod.ext ((hfst w.val).trans w.property.2).symm rfl
    exact (congrArg e.symm heq).trans (e.left_inv hw)
  · apply IsInducing.subtypeVal.isPreconnected_image.mp
    rw [Subtype.image_preimage_val, inter_eq_right.mpr hBZ]
    exact (convex_ball _ _).isPreconnected.image _ hgB
  · rintro w ⟨t, ht, he⟩
    apply hVW
    change w.val ∈ V
    exact he ▸ (hB ht).2.2

end Regular

end Hilbert16

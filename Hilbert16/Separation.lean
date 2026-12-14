module

public import Dulac.Flow.GermAlong
public import Dulac.Uniqueness
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Analytic.Uniqueness

@[expose] public section

/-!
# One represented orbit per regular component

Proposition 13.47. We use a local analytic retraction to express the
identity principle on a regular level set in ambient coordinates.
-/

open Set Filter Dulac Topology

namespace Hilbert16

noncomputable section

section Orbit

variable {P Q : Poly} {γ : ℝ → Plane}

/-- An entire solution of a polynomial differential equation is real analytic
at every time. We restrict the analytic flow to a segment around that time. -/
theorem solution_analyticAt (hγ : ∀ t, HasDerivAt γ (field P Q (γ t)) t) (t : ℝ) :
    AnalyticAt ℝ γ t := by
  let F : ℝ × Plane → Plane := fun p => field P Q p.2
  let z := fun u => γ (u + (t - 1))
  have hz : ∀ u ∈ Icc (0 : ℝ) 2, GermFlow.Solution F 0 z u :=
    fun u _ => ⟨solution_shift hγ (t - 1) u,
      ((analytic_field P Q) _ (mem_univ _)).comp analyticAt_snd⟩
  obtain ⟨f, U, hU, δ, hδ, heq, hf⟩ := GermFlow.analytic_along 0 (show (0:ℝ) ≤ 2 by norm_num) hz
  have ha := ((hf _ (mem_of_mem_nhds hU)).2 1 ⟨by linarith, by linarith⟩).1
  have hz' : AnalyticAt ℝ z 1 := by
    apply (ha.comp (analyticAt_const.prod analyticAt_id)).congr
    filter_upwards [Icc_mem_nhds (show (0:ℝ) < 1 by norm_num) (show (1:ℝ) < 2 by norm_num)]
      with u hu
    exact heq u hu
  let g : ℝ → ℝ := fun u => u - (t - 1)
  have hg : AnalyticAt ℝ g t := analyticAt_id.sub analyticAt_const
  have hgt : g t = 1 := by dsimp [g]; ring
  rw [← hgt] at hz'
  simpa only [g, z, Function.comp_def, sub_add_cancel] using hz'.comp hg

/-- Every short segment through an orbit point contains all sufficiently
nearby points of the orbit. Coincident times have identical shifted solutions,
so we may work with any positive period. -/
theorem periodic_solution_local_arc (hγ : ∀ t, HasDerivAt γ (field P Q (γ t)) t)
    {T : ℝ} (hT : 0 < T) (hp : Function.Periodic γ T) {a : ℝ} {I : Set ℝ} (hI : I ∈ 𝓝 a) :
    ∀ᶠ y in 𝓝 (γ a), y ∈ range γ → y ∈ γ '' I := by
  have hc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt
  have h : ∀ᶠ y in 𝓝 (γ a), ∀ t ∈ Icc 0 T, γ t = y → y ∈ γ '' I := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    by_cases he : γ t = γ a
    · have heq : (fun u => γ (u + t)) = fun u => γ (u + a) :=
        solution_eq (contDiff_field P Q).locallyLipschitz (solution_shift hγ t)
          (solution_shift hγ a) (a := 0) (by simpa using he)
      have hv : Tendsto (fun q : Plane × ℝ => q.2 - t + a) (𝓝 (γ a, t)) (𝓝 a) := by
        have : Continuous (fun q : Plane × ℝ => q.2 - t + a) := by fun_prop
        simpa only [sub_self, zero_add] using this.tendsto (γ a, t)
      filter_upwards [hv hI] with q hq he'
      refine ⟨q.2 - t + a, hq, ?_⟩
      simpa only [sub_add_cancel, he'] using (congrFun heq (q.2 - t)).symm
    · have hn : IsOpen {q : Plane × ℝ | γ q.2 ≠ q.1} :=
        isOpen_ne_fun (hc.comp continuous_snd) continuous_fst
      filter_upwards [hn.mem_nhds he] with q hq he'
      exact (hq he').elim
  filter_upwards [h] with y hy
  rintro ⟨t, rfl⟩
  obtain ⟨u, hu, he⟩ := hp.exists_mem_Ico₀ hT t
  exact hy u (Ico_subset_Icc_self hu) he.symm

/-- Locally a polynomial periodic orbit is the zero set of an analytic
map. We invert one scalar projection of the parametrization and subtract
the point reconstructed from it. -/
theorem periodicOrbit_locally_analytic {C : Set Plane} (hC : IsPeriodicOrbit (field P Q) C)
    {x : Plane} (hx : x ∈ C) :
    ∃ φ : Plane → Plane, AnalyticAt ℝ φ x ∧ ∀ᶠ y in 𝓝 x, y ∈ C ↔ φ y = 0 := by
  have hn := hC.ne_zero (contDiff_field P Q) hx
  obtain ⟨γ, hγ, ⟨T, hT, hp⟩, _, rfl⟩ := hC
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨l, hl⟩ : ∃ l : Plane →L[ℝ] ℝ, l (field P Q (γ a)) ≠ 0 := by
    by_cases h : (field P Q (γ a)).1 = 0
    · exact ⟨ContinuousLinearMap.snd ℝ ℝ ℝ, fun h' => hn (Prod.ext h h')⟩
    · exact ⟨ContinuousLinearMap.fst ℝ ℝ ℝ, h⟩
  have ha := solution_analyticAt hγ a
  let f := l ∘ γ
  have hf : AnalyticAt ℝ f a := (l.analyticAt _).comp ha
  have hd : HasDerivAt f (l (field P Q (γ a))) a :=
    l.hasFDerivAt.comp_hasDerivAt a (hγ a)
  have hd' := ((hf.contDiffAt (n := 1)).hasStrictDerivAt' hd one_ne_zero).hasStrictFDerivAt_equiv hl
  let g := hd'.localInverse _ _ _
  have hg : AnalyticAt ℝ g (f a) :=
    ((hf.contDiffAt (n := ⊤)).to_localInverse hd'.hasFDerivAt (by simp)).analyticAt
  have hga : g (l (γ a)) = a := hd'.localInverse_apply_image
  let φ := fun y => γ (g (l y)) - y
  have ha' : AnalyticAt ℝ γ (g (l (γ a))) := hga.symm ▸ ha
  have hgl : AnalyticAt ℝ (g ∘ l) (γ a) := hg.comp (f := l) (l.analyticAt _)
  refine ⟨φ, (ha'.comp (f := g ∘ l) hgl).sub analyticAt_id, ?_⟩
  filter_upwards [periodic_solution_local_arc hγ hT hp hd'.eventually_left_inverse] with y hy
  constructor
  · intro h
    obtain ⟨t, ht, rfl⟩ := hy h
    change g (l (γ t)) = t at ht
    simp [φ, ht]
  · intro h
    exact ⟨_, sub_eq_zero.mp h⟩

end Orbit

section Regular

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- Near a regular point, one can prescribe a new equation value while
retaining the projection onto the kernel of the differential. -/
theorem regular_levels {f : X → Y} {x : X}
    (hf : AnalyticAt ℝ f x) (hi : Function.Surjective (fderiv ℝ f x)) :
    ∃ R : Y × X → X, AnalyticAt ℝ R (f x, x) ∧ R (f x, x) = x ∧
      (∀ᶠ z in 𝓝 (f x, x), f (R z) = z.1) ∧ (∀ᶠ y in 𝓝 x, R (f y, y) = y) := by
  have := FiniteDimensional.complete ℝ X
  have := FiniteDimensional.complete ℝ Y
  let A := fderiv ℝ f x
  obtain ⟨p, hp⟩ := A.ker_closedComplemented_of_finiteDimensional_range
  let φ : ImplicitFunctionData ℝ X Y A.ker :=
    { leftFun := f
      leftDeriv := A
      rightFun := p
      rightDeriv := p
      pt := x
      hasStrictFDerivAt_leftFun := hf.hasStrictFDerivAt
      hasStrictFDerivAt_rightFun := p.hasStrictFDerivAt
      range_leftDeriv := LinearMap.range_eq_top.mpr hi
      range_rightDeriv := LinearMap.range_eq_of_proj hp
      isCompl_ker := LinearMap.isCompl_of_proj hp }
  let H := fun z : Y × X => (z.1, p z.2)
  have hH : AnalyticAt ℝ H (f x, x) :=
    analyticAt_fst.prod ((p.analyticAt x).comp_of_eq analyticAt_snd rfl)
  have ha := (φ.contDiffAt_implicitFunction (hf.contDiffAt (n := ⊤))
    (p.analyticAt x).contDiffAt (by simp)).analyticAt
  have hr := φ.leftFun_implicitFunction
  rw [φ.prodFun_apply] at ha hr
  exact ⟨Function.uncurry φ.implicitFunction ∘ H, ha.comp_of_eq hH rfl,
    φ.implicitFunction_apply_image.self_of_nhds, hH.continuousAt.eventually hr,
    φ.implicitFunction_apply_image⟩

/-- A real analytic submersion admits a local analytic retraction onto its
level set. We keep the kernel coordinate and set the equation coordinate
to its value at the base point. -/
theorem regular_retraction {f : X → Y} {x : X}
    (hf : AnalyticAt ℝ f x) (hi : Function.Surjective (fderiv ℝ f x)) :
    ∃ R : X → X, AnalyticAt ℝ R x ∧ R x = x ∧
      ∀ᶠ y in 𝓝 x, f (R y) = f x ∧ (f y = f x → R y = y) := by
  obtain ⟨R, hR, hx, hr, he⟩ := regular_levels hf hi
  have hg : AnalyticAt ℝ (fun y => (f x, y)) x := analyticAt_const.prod analyticAt_id
  refine ⟨fun y => R (f x, y), hR.comp_of_eq hg rfl, hx, ?_⟩
  filter_upwards [hg.continuousAt.eventually hr, he] with y h₁ h₂
  exact ⟨h₁, fun h => h ▸ h₂⟩

/-- An analytic endpoint constraint on a neighbourhood of one point
propagates along the whole regular component. Local analytic defining
equations suffice for the closed set of admissible endpoints. -/
theorem regular_propagation {U : Set X} {f : X → Y} {e : X → Plane}
    (hU : IsOpen U) (hf : AnalyticOnNhd ℝ f U)
    (hi : ∀ z ∈ {z | z ∈ U ∧ f z = 0}, Function.Surjective (fderiv ℝ f z))
    (he : AnalyticOnNhd ℝ e U) {z w : {z // z ∈ U ∧ f z = 0}}
    (hc : ConnectedComponents.mk z = ConnectedComponents.mk w)
    {C : Set Plane} (hC : IsClosed C)
    (hφ : ∀ x ∈ C, ∃ φ : Plane → Plane, AnalyticAt ℝ φ x ∧ ∀ᶠ y in 𝓝 x, y ∈ C ↔ φ y = 0)
    (hz : ∀ᶠ v in 𝓝 z, e v.val ∈ C) : e w.val ∈ C := by
  let Z := {x | x ∈ U ∧ f x = 0}
  let S := {v : Z | e v.val ∈ C}
  have hS : IsClosed S := by
    have he' : Continuous (fun v : Z => e v.val) :=
      continuous_iff_continuousAt.mpr fun v =>
        (he _ v.property.1).continuousAt.comp continuous_subtype_val.continuousAt
    exact hC.preimage he'
  have hcl : IsClopen (interior S) := by
    refine ⟨isClosed_iff_frequently.mpr fun v hv => ?_, isOpen_interior⟩
    have hvS : v ∈ S := isClosed_iff_frequently.mp hS v (hv.mono fun _ ht => interior_subset ht)
    obtain ⟨φ, ha, hφ⟩ := hφ (e v.val) hvS
    obtain ⟨R, hR, hRv, hfix⟩ := regular_retraction (hf _ v.property.1) (hi _ v.property)
    let H : X → Plane := φ ∘ e ∘ R
    have hH : AnalyticAt ℝ H v.val := by
      have heR : AnalyticAt ℝ (e ∘ R) v.val :=
        (show AnalyticAt ℝ e (R v.val) from hRv.symm ▸ he _ v.property.1).comp hR
      have ha' : AnalyticAt ℝ φ ((e ∘ R) v.val) := by simpa only [Function.comp_apply, hRv]
      exact ha'.comp heR
    have ht : Tendsto R (𝓝 v.val) (𝓝 v.val) := by
      simpa only [hRv] using hR.continuousAt.tendsto
    have hnear : ∀ᶠ x in 𝓝 v.val, AnalyticAt ℝ H x ∧ ContinuousAt R x ∧
        R x ∈ Z ∧ (x ∈ Z → R x = x) ∧ (e (R x) ∈ C ↔ H x = 0) := by
      filter_upwards [hH.eventually_analyticAt, hR.eventually_analyticAt, hfix,
        ht (hU.mem_nhds v.property.1), ht.eventually ((he _ v.property.1).continuousAt.eventually hφ)]
        with x ha hr hfix hu hC
      exact ⟨ha, hr.continuousAt, ⟨hu, hfix.1.trans v.property.2⟩,
        fun hx => hfix.2 (hx.2.trans v.property.2.symm), hC⟩
    obtain ⟨r, hr, hB⟩ := Metric.mem_nhds_iff.mp hnear
    let B := Metric.ball v.val r
    have hBn : ∀ᶠ a : Z in 𝓝 v, a.val ∈ B :=
      continuous_subtype_val.continuousAt (Metric.ball_mem_nhds _ hr)
    obtain ⟨a, haS, haB⟩ := (hv.and_eventually hBn).exists
    have hN : S ∈ 𝓝 a := mem_interior_iff_mem_nhds.mp haS
    rw [IsInducing.subtypeVal.nhds_eq_comap, mem_comap] at hN
    obtain ⟨N, hN, hNS⟩ := hN
    have hRa : R a.val = a.val := (hB haB).2.2.2.1 a.property
    have hzero : H =ᶠ[𝓝 a.val] 0 := by
      have hNa : N ∈ 𝓝 (R a.val) := by rwa [hRa]
      filter_upwards [Metric.isOpen_ball.mem_nhds haB, (hB haB).2.1 hNa] with x hx hrx
      have hRx : (⟨R x, (hB hx).2.2.1⟩ : Z) ∈ S := hNS hrx
      exact (hB hx).2.2.2.2.mp hRx
    have hHB : AnalyticOnNhd ℝ H B := fun _ hx => (hB hx).1
    have hBzero := hHB.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball _ _).isPreconnected haB hzero
    refine mem_interior_iff_mem_nhds.mpr (hBn.mono fun a ha => ?_)
    rw [← (hB ha).2.2.2.1 a.property]
    exact (hB ha).2.2.2.2.mpr (hBzero ha)
  have hzs : z ∈ interior S := mem_interior_iff_mem_nhds.mpr hz
  have hws : w ∈ interior S :=
    hcl.connectedComponent_subset hzs (ConnectedComponents.coe_eq_coe'.mp hc.symm)
  exact show w ∈ S from interior_subset hws

/-- Proposition 13.47, with the local endpoint property supplied by
Proposition 13.46. Only the first endpoint is needed. -/
theorem regular_separation {U : Set X} {f : X → Y} {e : X → Plane}
    (hU : IsOpen U) (hf : AnalyticOnNhd ℝ f U)
    (hi : ∀ z ∈ {z | z ∈ U ∧ f z = 0}, Function.Surjective (fderiv ℝ f z))
    (he : AnalyticOnNhd ℝ e U) {z w : {z // z ∈ U ∧ f z = 0}}
    (hc : ConnectedComponents.mk z = ConnectedComponents.mk w)
    {P Q : Poly} {C D : Set Plane} (hC : IsPeriodicOrbit (field P Q) C)
    (hD : IsPeriodicOrbit (field P Q) D) (hz : ∀ᶠ v in 𝓝 z, e v.val ∈ C)
    (hw : e w.val ∈ D) : C = D := by
  have hwC := regular_propagation hU hf hi he hc hC.isCompact.isClosed
    (fun _ hx => periodicOrbit_locally_analytic hC hx) hz
  exact hC.eq_of_meet hD (contDiff_field P Q).locallyLipschitz ⟨e w.val, hwC, hw⟩

end Regular

end

end Hilbert16

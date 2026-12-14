module

public import Hilbert16.Interior.Locus

@[expose] public section

/-! # One analytic graph per regular component and its derivative -/

noncomputable section
open Set Function Filter
open scoped Topology
namespace Hilbert16.GlobalGraph

variable {X Y E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : X → Y} {s : Set X} {u : X → E} {t : X → ℝ}

structure Projects (F : X → Y) (s : Set X) (t : X → ℝ) (u : X → E) : Prop where
  locus : Locus F s
  time : AnalyticOnNhd ℝ t s
  value : AnalyticOnNhd ℝ u s
  rank : ∀ x ∈ s, Surjective ((fderiv ℝ F x).prod (fderiv ℝ t x))
  kernel : ∀ x ∈ s, ∀ v, fderiv ℝ F x v = 0 → fderiv ℝ t x v = 0 → fderiv ℝ u x v = 0

variable (h : Projects F s t u)
namespace Projects

include h in
theorem graph : ∃ S : Sheet E, S.I = t '' s ∧ ∀ x ∈ s, u x = S.f (t x) := by
  have := FiniteDimensional.complete ℝ E
  have : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.mp h.locus.conn
  let T := fun x : s => t x.val
  let U := fun x : s => u x.val
  have hc : Continuous T := h.time.continuousOn.domRestrict
  have ho (x : s) : 𝓝 (T x) ≤ map T (𝓝 x) :=
    h.locus.open_at x (h.time _ x.property) (h.rank _ x.property)
  have hm (x : s) : ∃ g : ℝ → E, AnalyticAt ℝ g (T x) ∧ U =ᶠ[𝓝 x] g ∘ T := by
    let A := combined F t
    have ha (y) (hy : y ∈ s) : AnalyticAt ℝ A y := (h.locus.analytic y hy).prod (h.time y hy)
    have hd (y) (hy : y ∈ s) : fderiv ℝ A y = (fderiv ℝ F y).prod (fderiv ℝ t y) :=
      combined_deriv (h.locus.analytic y hy) (h.time y hy)
    have hi : Surjective (fderiv ℝ A x.val) := by rw [hd _ x.property]; exact h.rank _ x.property
    have hk : ∀ᶠ y in 𝓝 x.val, (A y).1 = 0 → ∀ v, fderiv ℝ A y v = 0 → fderiv ℝ u y v = 0 := by
      filter_upwards [h.locus.near _ x.property] with y hy hz v hv
      rw [hd y (hy hz)] at hv
      exact h.kernel y (hy hz) v (congrArg Prod.fst hv) (congrArg Prod.snd hv)
    obtain ⟨g,hg,he⟩ := local_factor (s := {z : Y × ℝ | z.1 = 0}) (ha _ x.property) hi (h.value _ x.property) hk
    have h₀ : (0,T x) = A x.val := Prod.ext (h.locus.zero _ x.property).symm rfl
    refine ⟨fun r => g (0,r),hg.comp_of_eq (analyticAt_const.prod analyticAt_id) h₀,?_⟩
    filter_upwards [continuous_subtype_val.continuousAt.eventually he] with y hy
    have hz := h.locus.zero _ y.property
    exact (hy hz).trans (congrArg g (Prod.ext hz rfl))
  obtain ⟨S,hS,hg⟩ := factor hc ho hm
  refine ⟨S,hS.trans ?_,fun x hx => hg ⟨x,hx⟩⟩
  ext r
  constructor
  · rintro ⟨x,rfl⟩
    exact mem_image_of_mem _ x.property
  rintro ⟨x,hx,rfl⟩
  exact ⟨⟨x,hx⟩,rfl⟩

include h in
omit [FiniteDimensional ℝ E] in
theorem tangent {g : ℝ → E} (he : ∀ x ∈ s, u x = g (t x)) {x : X} (hx : x ∈ s) :
    ∃ v, fderiv ℝ F x v = 0 ∧ fderiv ℝ t x v = 1 ∧ fderiv ℝ u x v = deriv g (t x) := by
  obtain ⟨q,hq,h₀,h₁⟩ := h.locus.lift hx (h.time _ hx) (h.rank _ hx)
  let v := deriv q (t x)
  have hv := hq.differentiableAt.hasDerivAt
  have hF : F ∘ q =ᶠ[𝓝 (t x)] 0 := h₁.mono fun _ hy => h.locus.zero _ hy.1
  have ht : t ∘ q =ᶠ[𝓝 (t x)] id := h₁.mono fun _ hy => hy.2
  have hu : u ∘ q =ᶠ[𝓝 (t x)] g := h₁.mono fun _ hy => (he _ hy.1).trans (congrArg g hy.2)
  refine ⟨v,?_,?_,?_⟩
  · have h' := ((h.locus.analytic _ hx).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq _ hv h₀.symm)
    exact h'.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq hF)
  · have h' := ((h.time _ hx).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq _ hv h₀.symm)
    exact h'.unique ((hasDerivAt_id _).congr_of_eventuallyEq ht)
  have h' := ((h.value _ hx).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq _ hv h₀.symm)
  exact (h'.congr_of_eventuallyEq hu.symm).deriv.symm

include h in
omit [FiniteDimensional ℝ E] in
theorem factors_derivative {g : ℝ → E} (he : ∀ x ∈ s, u x = g (t x)) {x : X} (hx : x ∈ s)
    {w : X} (hw : fderiv ℝ F x w = 0) : fderiv ℝ u x w = fderiv ℝ t x w • deriv g (t x) := by
  obtain ⟨v,hv,ht,hu⟩ := h.tangent he hx
  have h' := h.kernel x hx (w - fderiv ℝ t x w • v)
    (by simp [map_sub,map_smul,hw,hv]) (by simp [map_sub,map_smul,ht])
  simpa only [map_sub,map_smul,hu,sub_eq_zero] using h'

end Projects
end Hilbert16.GlobalGraph

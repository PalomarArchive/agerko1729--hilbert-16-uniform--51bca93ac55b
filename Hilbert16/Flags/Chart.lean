module

public import Hilbert16.Flags.Triangular
public import Hilbert16.Flags.Subsequence
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

@[expose] public section

/-!
# Regularity of the full flag chart

The triangular relations give an analytic inverse by back substitution,
and the forward map is analytic wherever the logged nodes are positive.
The inverse forces full column rank, while counting the independent
coordinates gives the opposite dimension inequality. This keeps all
original directions, even ordinary coordinates that vanish on the sequence.
-/

open Filter Asymptotics Set Function
open scoped Topology Classical

noncomputable section

namespace Hilbert16.Flags

variable {ι : Type*} [Fintype ι]

def projections (ι : Type*) [Fintype ι] : Finset ((ι → ℝ) → ℝ) :=
  Finset.univ.image (fun i (x : ι → ℝ) => x i)

namespace Frame

variable {f g : Frame (ι → ℝ)} {l : Filter (ι → ℝ)}

structure Initial (f : Frame (ι → ℝ)) : Prop where
  dep : f.dependent = ∅
  card : f.scales.card + f.ordinary.card ≤ Fintype.card ι
  span : Submodule.span ℝ (↑f.nodes : Set ((ι → ℝ) → ℝ)) = Submodule.span ℝ ↑(projections ι)

def domain (g : Frame (ι → ℝ)) : Set (ι → ℝ) :=
  {a | ∀ z ∈ g.dependent, 0 < z a}

abbrev Space (g : Frame (ι → ℝ)) := ↥g.coords → ℝ

def chart (g : Frame (ι → ℝ)) (x : ι → ℝ) : Space g := fun i => i.val x

omit [Fintype ι] in
theorem coords_subset_nodes (f : Frame (ι → ℝ)) : f.coords ⊆ f.nodes :=
  Finset.union_subset_union Finset.sdiff_subset (Finset.Subset.refl _)

omit [Fintype ι] in
theorem Valid.domain_mem (hg : g.Valid l) : g.domain ∈ l :=
  g.dependent.eventually_all.mpr fun z hz => (hg.scales.grows z (hg.dep hz)).eventually_gt_atTop 0

theorem Initial.linear (hf : f.Initial) {z} (hz : z ∈ f.nodes) :
    ∃ d : (ι → ℝ) →L[ℝ] ℝ, ⇑d = z := by
  have hm : z ∈ Submodule.span ℝ (↑(projections ι) : Set ((ι → ℝ) → ℝ)) :=
    hf.span ▸ Submodule.subset_span hz
  clear hz
  induction hm using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨ContinuousLinearMap.proj i, rfl⟩
  | zero => exact ⟨0, rfl⟩
  | add _ _ _ _ hy hz =>
    obtain ⟨d, rfl⟩ := hy
    obtain ⟨e, rfl⟩ := hz
    exact ⟨d + e, rfl⟩
  | smul c _ _ hy =>
    obtain ⟨d, rfl⟩ := hy
    exact ⟨c • d, rfl⟩

theorem Reaches.nodes_analytic (h : Reaches l f g) (hf : f.Initial)
    {a : ι → ℝ} (ha : a ∈ g.domain) : ∀ z ∈ g.nodes, AnalyticAt ℝ z a := by
  let P : Submodule ℝ ((ι → ℝ) → ℝ) :=
    { carrier := {z | AnalyticAt ℝ z a}
      zero_mem' := analyticAt_const
      add_mem' := fun h h' => h.add h'
      smul_mem' := fun _ _ h => h.const_smul }
  refine h.forward_substitute P (fun z hz => ?_) (fun z hz he => ?_)
  · obtain ⟨d, rfl⟩ := hf.linear hz
    exact d.analyticAt a
  · change AnalyticAt ℝ (Real.log ∘ z) a
    exact (analyticAt_log (ha z hz)).comp (show AnalyticAt ℝ z a from he)

theorem Reaches.open_domain (h : Reaches l f g) (hf : f.Initial) : IsOpen g.domain := by
  refine isOpen_iff_mem_nhds.mpr fun a ha => g.dependent.eventually_all.mpr fun z hz => ?_
  have hz' := h.nodes_analytic hf ha z (Finset.mem_union_left _ (h.valid.dep hz))
  exact hz'.continuousAt.eventually (lt_mem_nhds (ha z hz))

theorem Reaches.chart_analytic (h : Reaches l f g) (hf : f.Initial) :
    AnalyticOnNhd ℝ g.chart g.domain :=
  fun _ ha => AnalyticAt.pi fun i => h.nodes_analytic hf ha _ (coords_subset_nodes g i.2)

/-- The inverse expressions use only finite linear combinations and
exponentials, so they are analytic on the entire coordinate space. -/
theorem Reaches.exists_inverse [l.NeBot] (h : Reaches l f g) (hf : f.Initial) :
    ∃ Ψ : Space g → ι → ℝ, (∀ y, AnalyticAt ℝ Ψ y) ∧ ∀ a ∈ g.domain, Ψ (g.chart a) = a := by
  let P : Submodule ℝ ((ι → ℝ) → ℝ) :=
    { carrier := {z | ∃ F : Space g → ℝ, (∀ y, AnalyticAt ℝ F y) ∧
          ∀ a ∈ g.domain, F (g.chart a) = z a}
      zero_mem' := ⟨0, fun _ => analyticAt_const, fun _ _ => rfl⟩
      add_mem' := by
        rintro _ _ ⟨F, hf, he⟩ ⟨G, hg, he'⟩
        exact ⟨F + G, fun y => (hf y).add (hg y), fun a ha => congrArg₂ (· + ·) (he a ha) (he' a ha)⟩
      smul_mem' := by
        rintro c _ ⟨F, hf, he⟩
        exact ⟨c • F, fun y => (hf y).const_smul, fun a ha => congrArg (c • ·) (he a ha)⟩ }
  have hc : Submodule.span ℝ (↑g.nodes : Set ((ι → ℝ) → ℝ)) ≤ P := by
    refine h.valid.back_substitute P ⟨1, fun _ => analyticAt_const, fun _ _ => rfl⟩ ?_ ?_
    · intro z hz
      let d : Space g →L[ℝ] ℝ := ContinuousLinearMap.proj (⟨z, hz⟩ : g.coords)
      exact ⟨d, d.analyticAt, fun _ _ => rfl⟩
    · rintro z hz ⟨F, hF, he⟩
      exact ⟨Real.exp ∘ F, fun y => (hF y).rexp, fun a ha =>
        (congrArg Real.exp (he a ha)).trans (Real.exp_log (ha z hz))⟩
  have hp : ∀ i : ι, (fun x : ι → ℝ => x i) ∈ P := by
    intro i
    apply hc
    refine Submodule.span_mono (Finset.union_subset_union h.scales h.ordinary) ?_
    change _ ∈ Submodule.span ℝ (↑f.nodes : Set ((ι → ℝ) → ℝ))
    rw [hf.span]
    exact Submodule.subset_span (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  choose F hF he using hp
  exact ⟨fun y i => F i y, fun y => AnalyticAt.pi fun i => hF i y, fun a ha =>
    funext fun i => he i a ha⟩

/-- Full rank and equal dimensions in Lemma 4.10. -/
theorem Reaches.regular [l.NeBot] (h : Reaches l f g) (hf : f.Initial) :
    g.coords.card = Fintype.card ι ∧ ∀ a ∈ g.domain, Bijective (fderiv ℝ g.chart a) := by
  obtain ⟨Ψ, hΨ, hi⟩ := h.exists_inverse hf
  have hinj : ∀ a ∈ g.domain, Injective (fderiv ℝ g.chart a) := by
    intro a ha
    have hd := ((hΨ (g.chart a)).differentiableAt.hasFDerivAt.comp a
      (h.chart_analytic hf a ha).differentiableAt.hasFDerivAt)
    have he : id =ᶠ[𝓝 a] Ψ ∘ g.chart := by
      filter_upwards [(h.open_domain hf).mem_nhds ha] with b hb
      exact (hi b hb).symm
    have he' := (hd.congr_of_eventuallyEq he).unique (hasFDerivAt_id a)
    exact (show LeftInverse (fderiv ℝ Ψ (g.chart a)) (fderiv ℝ g.chart a) from
      DFunLike.congr_fun he').injective
  have hc : g.coords.card ≤ Fintype.card ι := by
    have hd := h.card_le
    simp only [free, hf.dep, Finset.sdiff_empty] at hd
    exact ((Finset.card_union_le _ _).trans hd).trans hf.card
  obtain ⟨a, ha⟩ := (show ∀ᶠ a in l, a ∈ g.domain from h.valid.domain_mem).exists
  have hd := LinearMap.finrank_le_finrank_of_injective (f := (fderiv ℝ g.chart a).toLinearMap)
    (hinj a ha)
  have he : Module.finrank ℝ (ι → ℝ) = Module.finrank ℝ (Space g) := by
    refine le_antisymm hd ?_
    simpa [Space] using hc
  refine ⟨by simpa [Space] using he.symm, fun a ha => ⟨hinj a ha, ?_⟩⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he
    (f := (fderiv ℝ g.chart a).toLinearMap)).mp (hinj a ha)

/-- In Lemma 4.1 the initial chart is a fixed linear isomorphism. -/
theorem Initial.linearEquiv [l.NeBot] (hf : f.Initial) (hv : f.Valid l) :
    ∃ e : (ι → ℝ) ≃L[ℝ] Space f, ⇑e = f.chart := by
  choose d hd using (fun i : f.coords => hf.linear (coords_subset_nodes f i.2))
  let A := ContinuousLinearMap.pi d
  have hA : ⇑A = f.chart := funext fun x => funext fun i => congrFun (hd i) x
  have hb := ((Reaches.refl hv).regular hf).2 0 (by simp [domain, hf.dep])
  rw [← hA, A.fderiv] at hb
  exact ⟨(LinearEquiv.ofBijective A.toLinearMap hb).toContinuousLinearEquiv, hA⟩

/-- Lemma 4.10. The full coordinate transformation is an analytic
diffeomorphism between open sets. -/
theorem Reaches.diffeomorphism [l.NeBot] (h : Reaches l f g) (hf : f.Initial) :
    let D := g.domain
    let U := g.chart '' D
    IsOpen D ∧ D ∈ l ∧ IsOpen U ∧ AnalyticOnNhd ℝ g.chart D ∧
      ∃ Ψ : Space g → ι → ℝ, AnalyticOnNhd ℝ Ψ U ∧ MapsTo Ψ U D ∧
        (∀ x ∈ D, Ψ (g.chart x) = x) ∧ (∀ y ∈ U, g.chart (Ψ y) = y) := by
  obtain ⟨Ψ, hΨ, hleft⟩ := h.exists_inverse hf
  refine ⟨h.open_domain hf, h.valid.domain_mem, ?_, h.chart_analytic hf,
    Ψ, fun y _ => hΨ y, ?_, hleft, ?_⟩
  · refine isOpen_iff_mem_nhds.mpr ?_
    rintro _ ⟨a, ha, rfl⟩
    let e := (LinearEquiv.ofBijective (fderiv ℝ g.chart a).toLinearMap
      ((h.regular hf).2 a ha)).toContinuousLinearEquiv
    have hd : HasStrictFDerivAt g.chart (e : (ι → ℝ) →L[ℝ] Space g) a :=
      (h.chart_analytic hf a ha).hasStrictFDerivAt
    rw [← hd.map_nhds_eq_of_equiv]
    exact image_mem_map ((h.open_domain hf).mem_nhds ha)
  · rintro _ ⟨a, ha, rfl⟩
    rwa [hleft _ ha]
  · rintro _ ⟨a, ha, rfl⟩
    rw [hleft _ ha]

end Frame
end Hilbert16.Flags

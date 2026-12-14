module

public import Hilbert16.Interior.GlobalGraph
public import Hilbert16.Interior.LocalFactor

@[expose] public section

/-! # Analytic slices of a connected regular level set -/

noncomputable section
open Set Function Filter
open scoped Topology
namespace Hilbert16.GlobalGraph

variable {X Y E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

structure Locus (F : X → Y) (s : Set X) : Prop where
  analytic : AnalyticOnNhd ℝ F s
  regular : ∀ x ∈ s, Surjective (fderiv ℝ F x)
  zero : ∀ x ∈ s, F x = 0
  near : ∀ x ∈ s, ∀ᶠ y in 𝓝 x, F y = 0 → y ∈ s
  conn : IsPreconnected s

variable {F : X → Y} {s : Set X} {u : X → E} {x : X}

def source (U : Set X) (F : X → Y) := {x ∈ U | F x = 0}

def component {U : Set X} {F : X → Y} (a : source U F) : Set X := Subtype.val '' connectedComponent a

theorem component_locus {U : Set X} (ho : IsOpen U) (hF : AnalyticOnNhd ℝ F U)
    (hr : ∀ x ∈ source U F, Surjective (fderiv ℝ F x)) (a : source U F) :
    Locus F (component a) := by
  have : LocallyConnectedSpace (source U F) := regular_locallyConnectedSpace ho
    (fun z hz => (hF z hz).contDiffAt) hr
  have hs : component a ⊆ source U F := by rintro _ ⟨w,_,rfl⟩; exact w.property
  refine ⟨fun _ hx => hF _ (hs hx).1,fun _ hx => hr _ (hs hx),fun _ hx => (hs hx).2,?_,
    isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn⟩
  rintro _ ⟨w,hw,rfl⟩
  have ht := isOpen_connectedComponent.mem_nhds hw
  rw [Topology.IsInducing.subtypeVal.nhds_eq_comap,mem_comap] at ht
  obtain ⟨V,hV,hv⟩ := ht
  filter_upwards [hV,ho.eventually_mem w.property.1] with z hz hu he
  exact ⟨⟨z,hu,he⟩,hv hz,rfl⟩

def combined (F : X → Y) (u : X → E) (x : X) := (F x,u x)

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] [FiniteDimensional ℝ E] in
theorem combined_deriv (hf : AnalyticAt ℝ F x) (hu : AnalyticAt ℝ u x) :
    fderiv ℝ (combined F u) x = (fderiv ℝ F x).prod (fderiv ℝ u x) :=
  (hf.differentiableAt.hasFDerivAt.prodMk hu.differentiableAt.hasFDerivAt).fderiv

variable (h : Locus F s)
namespace Locus

include h in
theorem lift (hx : x ∈ s) (hu : AnalyticAt ℝ u x)
    (hr : Surjective ((fderiv ℝ F x).prod (fderiv ℝ u x))) :
    ∃ g : E → X, AnalyticAt ℝ g (u x) ∧ g (u x) = x ∧
      ∀ᶠ t in 𝓝 (u x), g t ∈ s ∧ u (g t) = t := by
  have hF := h.analytic x hx
  rw [← combined_deriv hF hu] at hr
  obtain ⟨R,hR,he,hr⟩ := right_inverse (hF.prod hu) hr
  let i := fun t : E => (F x,t)
  have hi : AnalyticAt ℝ i (u x) := analyticAt_const.prod analyticAt_id
  have ha : AnalyticAt ℝ (R ∘ i) (u x) := hR.comp_of_eq hi rfl
  have ht : Tendsto (R ∘ i) (𝓝 (u x)) (𝓝 x) := by
    simpa only [show (R ∘ i) (u x) = x from he] using ha.continuousAt.tendsto
  refine ⟨R ∘ i,ha,he,?_⟩
  filter_upwards [hi.continuousAt.eventually hr,ht.eventually (h.near x hx)] with t ht hz
  exact ⟨hz ((congrArg Prod.fst ht).trans (h.zero _ hx)),congrArg Prod.snd ht⟩

include h in
theorem open_at (x : s) (hu : AnalyticAt ℝ u x.val)
    (hr : Surjective ((fderiv ℝ F x.val).prod (fderiv ℝ u x.val))) :
    𝓝 (u x.val) ≤ map (fun z : s => u z.val) (𝓝 x) := by
  obtain ⟨g,hg,hx,he⟩ := h.lift x.property hu hr
  intro U hU
  rw [mem_map,Topology.IsInducing.subtypeVal.nhds_eq_comap,mem_comap] at hU
  obtain ⟨V,hV,hv⟩ := hU
  have ht : Tendsto g (𝓝 (u x.val)) (𝓝 x.val) := by simpa only [hx] using hg.continuousAt.tendsto
  filter_upwards [ht hV,he] with t ht he
  exact he.2 ▸ hv (show (⟨g t,he.1⟩ : s) ∈ Subtype.val ⁻¹' V from ht)

include h in
theorem constant (hu : AnalyticOnNhd ℝ u s)
    (hk : ∀ x ∈ s, ∀ v, fderiv ℝ F x v = 0 → fderiv ℝ u x v = 0) : (u '' s).Subsingleton := by
  have : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.mp h.conn
  have he (x : s) : ∀ᶠ y : s in 𝓝 x, u y.val = u x.val := by
    obtain ⟨f,_,he⟩ := local_factor (s := {0}) (h.analytic _ x.property) (h.regular _ x.property)
      (hu _ x.property) ((h.near _ x.property).mono fun y hy h' => hk y (hy h'))
    have hc := he.self_of_nhds (h.zero _ x.property)
    filter_upwards [continuous_subtype_val.continuousAt.eventually he] with y hy
    rw [hc,hy (h.zero _ y.property),h.zero _ y.property,h.zero _ x.property]
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  have hs : IsClopen {z : s | u z.val = u y} := by
    constructor
    · apply isOpen_compl_iff.mp
      exact isOpen_iff_mem_nhds.mpr fun z hz => (he z).mono fun _ hw h => hz (hw.symm.trans h)
    exact isOpen_iff_mem_nhds.mpr fun z hz => (he z).mono fun _ hw => hw.trans hz
  exact isPreconnected_univ.subset_isClopen hs ⟨⟨y,hy⟩,mem_univ _,rfl⟩ (mem_univ (⟨x,hx⟩ : s))

end Locus
end Hilbert16.GlobalGraph

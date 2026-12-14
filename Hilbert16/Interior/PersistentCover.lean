module

public import Hilbert16.Interior.PlaneCover
public import Hilbert16.Interior.PlaneTests

@[expose] public section

/-! # Counting persistent constrained components -/

noncomputable section
open Set Function Filter Dulac
open scoped Topology
namespace Hilbert16.Geometry
open RegularCover GlobalGraph PlaneTests

variable {α P X Y : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

theorem persistent_component {U : Set X} {F : X → Y} {f : X → ℝ} (ho : IsOpen U)
    (hF : AnalyticOnNhd ℝ F U) (hf : AnalyticOnNhd ℝ f U)
    (hr : ∀ x ∈ source U F, Surjective (fderiv ℝ F x)) (a : source U F)
    (ha : ∀ᶠ y in 𝓝 a.val, F y = 0 → f y = 0) : ∀ x ∈ component a, f x = 0 := by
  let e := fun x => (f x,(0:ℝ))
  have he : AnalyticOnNhd ℝ e U := fun x hx => (hf _ hx).prod analyticAt_const
  have he' : ∀ᶠ v : source U F in 𝓝 a, e v.val ∈ ({0} : Set Plane) := by
    filter_upwards [continuous_subtype_val.continuousAt.eventually ha] with y hy
    exact Prod.ext (hy y.property.2) rfl
  rintro x ⟨z,hz,rfl⟩
  have h := regular_propagation ho hF hr he (ConnectedComponents.coe_eq_coe'.mpr hz).symm
    isClosed_singleton (fun x _ => ⟨id,analyticAt_id,Eventually.of_forall fun _ => Iff.rfl⟩) he'
  exact congrArg Prod.fst h

omit [FiniteDimensional ℝ P] in
theorem regular_cover {p : α → P} {u : P × X → Plane} {W : α → Plane → Plane}
    {D : Datum P X Y} (hn : D.ComponentBound) (hi : D.FullRank)
    {s : P → Set X} (hs : ∀ p x, x ∈ s p → (p,x) ∈ D.dom.U)
    {f : P × X → ℝ} (hf : AnalyticOnNhd ℝ f D.dom.U)
    (H : ∀ a T, Locus (slice D.f (p a)) T → T ⊆ D.fibre (p a) →
       (∀ x ∈ T, f (p a,x) = 0) → (T ∩ s (p a)).Nonempty → Kind (W a) (slice u (p a) '' T)) :
    (cover p u W).good (persistent s D.f f) := by
  obtain ⟨n,hn⟩ := hn
  refine ⟨n,fun a => ?_⟩
  let r := p a
  let U := (D.slice r).U
  let F := slice D.f r
  let S := persistent s D.f f r
  let Z := source U F
  let e := slice u r
  let B := {z : Z | z.val ∈ S}
  have he : e '' S ⊆ (e ∘ Subtype.val) '' B := by
    rintro y ⟨x,hx,rfl⟩
    exact ⟨⟨x,hs _ _ hx.1.1,hx.1.2.1⟩,hx,rfl⟩
  have hU : IsOpen U := (D.slice r).isOpen
  have hF : AnalyticOnNhd ℝ F U := D.analytic_eqn r
  have hg : AnalyticOnNhd ℝ (slice f r) U := fun x hx => (hf _ hx).comp (analyticAt_const.prod analyticAt_id)
  have hI : ∀ x ∈ Z, Surjective (fderiv ℝ F x) := by
    intro x hx
    exact jac_eq (D.analytic (r,x) hx.1) ▸ hi r x hx
  refine (Classed.components (X := Z) (hn r) ?_).mono he
  intro z hz
  have hz' : ∀ᶠ y in 𝓝 z.val, F y = 0 → slice f r y = 0 := hz.2
  have ht : component z ⊆ D.fibre r := by rintro _ ⟨w,_,rfl⟩; exact w.property
  have hu := H a (component z) (component_locus hU hF hI z) ht
    (persistent_component hU hF hg hI z hz') ⟨z.val,⟨z,mem_connectedComponent,rfl⟩,hz.1.1⟩
  rw [component,image_image] at hu
  exact hu

end Hilbert16.Geometry

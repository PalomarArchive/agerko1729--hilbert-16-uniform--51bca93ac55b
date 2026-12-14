module

public import Hilbert16.Structural

@[expose] public section

/-!
# Effective arguments at the boundary (§§3.23, 14.32)

A total function in Lean can have arbitrary values off its declared open set.
Only agreement on that set is needed, even for expressions containing jets.
-/ 

noncomputable section
open Set Function Filter Topology
namespace Hilbert16

variable {E X Y A B : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
variable {U U' : Set E} {W : Set X} {a : E → A} {f : E → B}
  {π : E →L[ℝ] X} {b : X → Y} {x : X}

/-- Local extension of a leaf on its own open argument domain. -/
def ExtendsAt (b : X → Y) (W : Set X) (x : X) : Prop :=
  ∃ g : X → Y, AnalyticAt ℝ g x ∧ ∀ᶠ v in 𝓝 x, v ∈ W → g v = b v

theorem Structural.mono (hf : Structural U a f) (hs : U' ⊆ U) : Structural U' a f := by
  induction hf with
  | stop hg => exact .stop (hg.mono hs)
  | exp hg _ ih => exact .exp (hg.mono hs) ih
  | log hg hp _ ih => exact .log (hg.mono hs) (fun y hy => hp y (hs hy)) ih

theorem Structural.finite_near_extension (hf : Structural U a f)
    (ho : IsOpen U) (ha : RationalJet b π U a) (hw : IsOpen W) (hm : MapsTo π U W)
    (he : ExtendsAt b W x) :
    ∃ V ∈ 𝓝 x, ((U ∩ π ⁻¹' V) ∩ isolatedZeros f).Finite := by
  obtain ⟨g,hg,he⟩ := he
  obtain ⟨T,hT,ht,hx⟩ := mem_nhds_iff.mp (hg.eventually_analyticAt.and he)
  let S := U ∩ π ⁻¹' T
  have hS : IsOpen S := ho.inter (ht.preimage π.continuous)
  have hW : AnalyticOnNhd ℝ g (T ∩ W) := fun _ hv => (hT hv.1).1
  have hh : RationalJet g (ContinuousLinearMap.id ℝ X) (T ∩ W) b :=
    (JetPoly.leaf Jet.base).rational.congr (fun _ hv => (hT hv.1).2 hv.2)
  have h₁ : RationalJet g π S a :=
    RationalJet.substitute hW (ht.inter hw) (fun _ hv => hv) hh
      (ha.mono inter_subset_left) (fun _ hv => ⟨hv.2,hm hv.1⟩)
  obtain ⟨V,hV,hfin⟩ := (hf.mono inter_subset_left).finite_near hS h₁ hg
  refine ⟨T ∩ V,inter_mem (ht.mem_nhds hx) hV,hfin.subset ?_⟩
  exact fun _ hv => ⟨⟨⟨hv.1.1,hv.1.2.1⟩,hv.1.2.2⟩,hv.2⟩

theorem Structural.finite_of_extension (hf : Structural U a f)
    (ho : IsOpen U) (ha : RationalJet b π U a) (hw : IsOpen W) (hm : MapsTo π U W)
    (z : ℕ → E) (hz : ∀ i, z i ∈ U ∩ isolatedZeros f)
    (hx : Tendsto (π ∘ z) atTop (𝓝 x)) (he : ExtendsAt b W x) : (range z).Finite := by
  obtain ⟨V,hV,hfin⟩ := hf.finite_near_extension ho ha hw hm he
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hx hV)
  refine (((finite_Iio N).image z).union hfin).subset ?_
  rintro _ ⟨i,rfl⟩
  rcases lt_or_ge i N with h | h
  · exact Or.inl ⟨i,h,rfl⟩
  · exact Or.inr ⟨⟨(hz i).1,hN i h⟩,(hz i).2⟩

/-- In a finite-dimensional space a sequence with no convergent
subsequence escapes every ball. -/
theorem escapes_of_no_limit {u : ℕ → X}
    (h : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ x, ¬ Tendsto (u ∘ φ) atTop (𝓝 x)) :
    Tendsto (fun i => ‖u i‖) atTop atTop := by
  refine tendsto_atTop.mpr fun R => ?_
  by_contra hn
  have hk : ∃ᶠ i in atTop, u i ∈ Metric.closedBall 0 R := by
    refine (not_eventually.mp hn).mono fun i hi => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_not_ge hi
  obtain ⟨x,_,φ,hφ,hx⟩ := (isCompact_closedBall (0:X) R).tendsto_subseq' hk
  exact h φ hφ x hx

/-- Only extension at actual finite subsequential limits is required.
No lower bound on the margins of the solutions is imposed. -/
theorem Structural.escape (hf : Structural U a f)
    (ho : IsOpen U) (ha : RationalJet b π U a) (hw : IsOpen W) (hm : MapsTo π U W)
    (z : ℕ → E) (hz : ∀ i, z i ∈ U ∩ isolatedZeros f) (hinj : Injective z)
    (he : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ x, Tendsto (π ∘ z ∘ φ) atTop (𝓝 x) →
      ExtendsAt b W x) :
    Tendsto (fun i => ‖π (z i)‖) atTop atTop := by
  refine escapes_of_no_limit (u := π ∘ z) fun φ hφ x hx => ?_
  exact infinite_range_of_injective (hinj.comp hφ.injective)
    (hf.finite_of_extension ho ha hw hm (z ∘ φ) (fun i => hz (φ i)) hx (he φ hφ x hx))

end Hilbert16

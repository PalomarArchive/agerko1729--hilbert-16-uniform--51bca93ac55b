module

public import Hilbert16.Interior.TangentPaths

@[expose] public section

/-!
# Finitely many regular equations at nonpersistent zeros

At a zero of an analytic function on a regular parameter fibre,
either the function vanishes on a neighborhood in the fibre, or
one of a fixed finite list of equations cuts the fibre regularly.
The added equations are analytic at the compact boundary too.
-/

noncomputable section
open Set Function Module Filter
open scoped Topology
namespace Hilbert16.TangentDirections

variable {P X Y : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem prod_surjective {A : X →L[ℝ] Y} {b : X →L[ℝ] ℝ} (hA : Surjective A)
    {u : X} (hu : A u = 0) (hb : b u ≠ 0) : Surjective (A.prod b) := by
  rintro ⟨y,t⟩
  obtain ⟨x,hx⟩ := hA y
  refine ⟨x+((t-b x)/b u) • u,?_⟩
  change (A _,b _) = _
  simp [map_add,map_smul,hu,hb,hx]

def lift (F : P × X → Y) (f : P × X → ℝ) (z : P × X) := (F z,f z)

variable {K : Set (P × X)} {F : P × X → Y} {f : P × X → ℝ} {z : P × X}

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem jac_lift (hF : AnalyticAt ℝ F z) (hf : AnalyticAt ℝ f z) :
    jac (lift F f) z = (jac F z).prod (jac f z) := by
  unfold jac lift
  rw [(hF.differentiableAt.hasFDerivAt.prodMk hf.differentiableAt.hasFDerivAt).fderiv]
  rfl

def RegularTests (K : Set (P × X)) (F : P × X → Y) (f : P × X → ℝ)
    (S : Finset (P × X → ℝ)) (p : P) (x : X) : Prop :=
  (p,x) ∈ K → f (p,x) = 0 →
    (∀ᶠ y in 𝓝 x, F (p,y) = F (p,x) → f (p,y) = 0) ∨
      ∃ g ∈ S, g (p,x) = 0 ∧ Surjective (jac (lift F g) (p,x))

theorem tests_of_minor (hk : IsCompact K) (hF : AnalyticOnNhd ℝ F K) (hf : AnalyticOnNhd ℝ f K)
    (B : Y →L[ℝ] X) : ∃ S : Finset (P × X → ℝ),
      (∀ g ∈ S, AnalyticOnNhd ℝ g K) ∧ ∀ p x, minor F B (p,x) ≠ 0 → RegularTests K F f S p x := by
  classical
  let v := dir F B
  let t := Probe.test v f
  have hv (i) : AnalyticOnNhd ℝ (v i) K := fun z hz => analytic_dir (hF z hz) _
  have ht (i) : AnalyticOnNhd ℝ (t i) K := fun z hz => Probe.analytic (fun j => hv j z hz) (hf z hz) i
  obtain ⟨W,hW⟩ := Probe.finite_cover hk hv hf
  let S := W.biUnion fun w => w.tails.toFinset
  refine ⟨S.image t,?_,fun p x hd hx h0 => ?_⟩
  · rintro g hg
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hg
    exact ht j
  obtain ⟨T,hT,hc⟩ := hW _ hx
  by_cases h : ∀ w ∈ T, t w (p,x) = 0
  · exact Or.inl (vanishing (hF _ hx) (hf _ hx) hd hc h)
  push Not at h
  obtain ⟨w,hw,h⟩ := h
  obtain ⟨j,hj,hz,i,hi⟩ := Probe.first_nonzero h0 h
  have hj' : j ∈ S := Finset.mem_biUnion.mpr ⟨w,hT hw,hj⟩
  refine Or.inr ⟨t j,Finset.mem_image_of_mem _ hj',hz,?_⟩
  rw [jac_lift (hF _ hx) (ht j _ hx)]
  have hs : Surjective (jac F (p,x)) := by
    intro y
    obtain ⟨u,hu⟩ := ((determinant_ne_zero _).mp hd).2 y
    exact ⟨B u,hu⟩
  exact prod_surjective hs (null _ B (finBasis ℝ X i)) hi

theorem finite_rank_tests (hk : IsCompact K) (hF : AnalyticOnNhd ℝ F K) (hf : AnalyticOnNhd ℝ f K) :
    ∃ S : Finset (P × X → ℝ), (∀ g ∈ S, AnalyticOnNhd ℝ g K) ∧
      ∀ p x, Surjective (jac F (p,x)) → RegularTests K F f S p x := by
  classical
  choose s hs ht using (show ∀ i : MinorIndex X Y, ∃ S : Finset (P × X → ℝ),
    (∀ g ∈ S, AnalyticOnNhd ℝ g K) ∧ ∀ p x, minor F (columns i) (p,x) ≠ 0 →
      RegularTests K F f S p x from fun i => tests_of_minor hk hF hf (columns i))
  refine ⟨Finset.univ.biUnion s,?_,fun p x hi hx hz => ?_⟩
  · intro g hg
    obtain ⟨i,_,hg⟩ := Finset.mem_biUnion.mp hg
    exact hs _ _ hg
  obtain ⟨i,hi⟩ := exists_columns_bijective hi
  rcases ht i p x ((determinant_ne_zero _).mpr hi) hx hz with h|⟨g,hg,h⟩
  · exact Or.inl h
  exact Or.inr ⟨g,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hg⟩,h⟩

end Hilbert16.TangentDirections

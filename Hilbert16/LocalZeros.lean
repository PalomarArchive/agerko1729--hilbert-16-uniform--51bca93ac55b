module

public import Hilbert16.Clearing
public import Mathlib.Analysis.Analytic.Uniqueness

@[expose] public section

/-!
# Local finiteness and Weierstrass coordinates

Finiteness here concerns *isolated* zeros. The ambient analytic zero
locus may contain positive-dimensional components. Local finiteness
at a point also rules out accumulation at singular nonisolated zeros.
-/

noncomputable section
open Set Function Filter
open scoped Topology

namespace Hilbert16

def FiniteNear {E : Type*} [TopologicalSpace E] (S : Set E) (x : E) : Prop :=
  ∃ K : Set E, K.Finite ∧ ∀ᶠ y in 𝓝 x, y ∈ S → y ∈ K

section
variable {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B] [Zero C]

theorem isolated_comp_homeo (e : A ≃ₜ B) (f : B → C) (a : A) :
    a ∈ isolatedZeros (f ∘ e) ↔ e a ∈ isolatedZeros f := by
  constructor
  · rintro ⟨h,hi⟩
    refine ⟨h, ?_⟩
    have he : Tendsto e.symm (𝓝 (e a)) (𝓝 a) := by simpa using (e.symm.continuous.continuousAt (x := e a)).tendsto
    filter_upwards [he.eventually hi] with b hb h0
    exact e.symm.injective (by simpa using hb (by simpa using h0))
  · rintro ⟨h,hi⟩
    exact ⟨h, (e.continuous.continuousAt.tendsto.eventually hi).mono fun _ hh hz => e.injective (hh hz)⟩

theorem finiteNear_of_homeo (e : A ≃ₜ B) (f : B → C) (a : A)
    (h : FiniteNear (isolatedZeros (f ∘ e)) a) : FiniteNear (isolatedZeros f) (e a) := by
  obtain ⟨K,hK,hh⟩ := h
  refine ⟨e '' K, hK.image e, ?_⟩
  have he : Tendsto e.symm (𝓝 (e a)) (𝓝 a) := by simpa using (e.symm.continuous.continuousAt (x := e a)).tendsto
  filter_upwards [he.eventually hh] with b hb h0
  exact ⟨e.symm b, hb ((isolated_comp_homeo e f _).mpr (by simpa using h0)), e.apply_symm_apply b⟩

theorem finiteNear_of_germ {D : Type*} [Zero D] {f : A → C} {g : A → D} {a : A}
    (he : ∀ᶠ z in 𝓝 a, f z = 0 ↔ g z = 0) (hg : FiniteNear (isolatedZeros g) a) :
    FiniteNear (isolatedZeros f) a := by
  obtain ⟨K,hK,h⟩ := hg
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_eventually_nhds.mpr he, h] with z hz h' h0
  exact h' ((isolatedZeros_of_germ hz).mp h0)

theorem finiteNear_zero {a : A} [PerfectSpace A] (f : A → C)
    (h : f =ᶠ[𝓝 a] 0) : FiniteNear (isolatedZeros f) a := by
  refine ⟨∅, finite_empty, ?_⟩
  filter_upwards [eventually_eventually_nhds.mpr h] with z hz hi
  have he : ∀ᶠ w in 𝓝[≠] z, w = z := ((hi.2.and hz).mono
    (fun _ hw => hw.1 hw.2)).filter_mono nhdsWithin_le_nhds
  obtain ⟨_, he, hn⟩ := (he.and self_mem_nhdsWithin).exists
  exact hn he

theorem finiteNear_compact {K S : Set A} (hk : IsCompact K) (h : ∀ x ∈ K, FiniteNear S x) :
    (K ∩ S).Finite := by
  classical
  have hh : ∀ x : A, ∃ V ∈ 𝓝 x, x ∈ K → (V ∩ S).Finite := by
    intro x
    by_cases hx : x ∈ K
    · obtain ⟨T,hT,he⟩ := h x hx
      exact ⟨_,he,fun _ => hT.subset fun _ hy => hy.1 hy.2⟩
    · exact ⟨univ,univ_mem,fun h => (hx h).elim⟩
  choose V hv hs using hh
  obtain ⟨t,ht,hsub⟩ := hk.elim_nhds_subcover V fun x _ => hv x
  refine (t.finite_toSet.biUnion (fun x hx => hs x (ht x hx))).subset ?_
  rintro y ⟨hy,hS⟩
  obtain ⟨x,hx,hv'⟩ := mem_iUnion₂.mp (hsub hy)
  exact mem_iUnion₂.mpr ⟨x,hx,hv',hS⟩

end

namespace WeierstrassCoordinates
variable {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A shear and rescaling sending the vertical unit vector to v. -/
def shear (v : E × ℝ) (hv : v.2 ≠ 0) : (E × ℝ) ≃L[ℝ] (E × ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => (z.1 + z.2 • v.1, z.2 * v.2)
      invFun := fun z => (z.1 - (z.2 / v.2) • v.1, z.2 / v.2)
      left_inv := fun z => by simp [hv]
      right_inv := fun z => by simp [hv]
      map_add' := fun z w => by
        ext <;> simp [add_smul, add_mul, add_add_add_comm]
      map_smul' := fun c z => by
        ext <;> simp [smul_add, smul_smul, mul_assoc] }

theorem shear_vertical (v : E × ℝ) (hv : v.2 ≠ 0) (t : ℝ) : shear v hv (0,t) = t • v := by
  change (0 + t • v.1,t * v.2) = t • v
  rw [zero_add]
  rfl

/-- A nonzero analytic germ is nonzero on some line transverse
to any given coordinate hyperplane. -/
theorem vertical_germ {f : E × ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    (hn : ¬ f =ᶠ[𝓝 0] 0) :
    ∃ e : (E × ℝ) ≃L[ℝ] (E × ℝ), ¬ (fun t : ℝ => f (e (0,t))) =ᶠ[𝓝 0] 0 := by
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp hf.eventually_analyticAt
  have hv : ∃ v ∈ Metric.ball (0 : E × ℝ) r, f v ≠ 0 ∧ v.2 ≠ 0 := by
    have hex : ∃ w ∈ Metric.ball (0 : E × ℝ) r, f w ≠ 0 := by
      by_contra! hh
      exact hn (mem_of_superset (Metric.ball_mem_nhds _ hr) hh)
    obtain ⟨⟨x,t⟩,hb,hw⟩ := hex
    by_cases h : t ≠ 0
    · exact ⟨(x,t),hb,hw,h⟩
    have he : t = 0 := not_ne_iff.mp h
    subst t
    have H : ∀ᶠ u in 𝓝 (0 : ℝ), (x,u) ∈ Metric.ball (0 : E × ℝ) r ∧ f (x,u) ≠ 0 :=
      (continuousAt_const.prodMk continuousAt_id).tendsto.eventually
        ((Metric.isOpen_ball.eventually_mem hb).and ((hB hb).continuousAt.eventually_ne hw))
    obtain ⟨u, hu, hu'⟩ := ((H.filter_mono nhdsWithin_le_nhds).and
      (show ∀ᶠ u in 𝓝[≠] (0:ℝ), u ≠ 0 from self_mem_nhdsWithin)).exists
    exact ⟨(x,u),hu.1,hu.2,hu'⟩
  obtain ⟨v,hv,hne,hv'⟩ := hv
  refine ⟨shear v hv', fun he => ?_⟩
  simp only [shear_vertical] at he
  have ha : AnalyticOnNhd ℝ (fun t : ℝ => f (t • v)) (Icc 0 1) := by
    intro t ht
    have hin : t • v ∈ Metric.ball (0 : E × ℝ) r := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (mem_ball_zero_iff.mp hv)
    exact (hB hin).comp (f := fun t : ℝ => t • v) (analyticAt_id.smul analyticAt_const)
  have hh := ha.eqOn_of_preconnected_of_eventuallyEq (g := fun _ => (0 : ℝ)) (fun _ _ => analyticAt_const)
    isPreconnected_Icc (left_mem_Icc.mpr zero_le_one) he (right_mem_Icc.mpr zero_le_one)
  exact hne (by simpa using hh)

end WeierstrassCoordinates
end Hilbert16
